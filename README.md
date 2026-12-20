# rattle-toposort

[![verify](https://github.com/telotonet/rattle-toposort/actions/workflows/verify.yml/badge.svg)](https://github.com/telotonet/rattle-toposort/actions/workflows/verify.yml)

Topological sort with cycle detection for Rattle, with machine-checked contracts. For build systems, task schedulers, migration runners and anything else that has to order jobs by their dependencies.

Unofficial: this project is not affiliated with or endorsed by Anthropic. Rattle is a research preview; this crate was checked against upstream commit `3237c14`.

## What it does

A graph has the vertices `0..n` and a slice of edges `(from, to)`, meaning "`from` must come before `to`". Self-loops and repeated edges are allowed.

```rattle
pub fn toposort(n: usize, edges: &[(usize, usize)]) -> Result<Vec<usize>, Vec<usize>>
pub fn edges_in_range(n: usize, edges: &[(usize, usize)]) -> bool
```

`toposort` returns either `Ok(order)`, every vertex exactly once with each edge pointing forward, or `Err(cycle)`, the distinct vertices `c0, c1, .., ck` of a cycle `c0 → c1 → .. → ck → c0` in the graph. A cycle is the proof that no order exists, which is what a build tool wants to show its user.

The algorithm works in rounds. Each round makes one pass over the edges to find, for every vertex not yet placed, an incoming edge from another unplaced vertex, then places every vertex that has none. A round that places nothing has found a vertex whose every unplaced predecessor has one in turn; walking back along those edges must repeat a vertex, and the repeated stretch is the cycle. Each round costs O(n + edges), and the number of rounds is at most the number of vertices on the longest path (so O(n · (n + edges)) in the worst case, a chain, and far less for wide graphs).

## Guarantees

Both functions are `#[total]`: they never panic and always return. The contracts, verbatim:

```rattle
pub fn edges_in_range(n: usize, edges: &[(usize, usize)]) -> bool
    ensures sound { result ≡ true → specs.InRange n edges.now }
    ensures exact { result ≡ false → specs.InRange n edges.now → ⊥ }

pub fn toposort(n: usize, edges: &[(usize, usize)]) -> Result<Vec<usize>, Vec<usize>>
    requires { specs.InRange n edges.now }
    ensures sorted { (order : List ℕ) → result ≡ Ok order → specs.IsTopoOrder n edges.now order }
    ensures cycle { (c : List ℕ) → result ≡ Err c → specs.IsCycle edges.now c }
    ensures no_order { (c : List ℕ) → result ≡ Err c → (o : List ℕ) → specs.IsTopoOrder n edges.now o → ⊥ }
```

The definitions, from [`specs/Lib.antt`](specs/Lib.antt):

```antt
-- Every edge joins two vertices below n.
InRange n edges = (e u v : ℕ) → get_elem? edges e ≡ Some (u, v) → (u < n) × (v < n)

-- A topological order: each vertex below n exactly once, and each edge points forward.
IsTopoOrder n edges order =
    (length order ≡ n) × NoDup order × Below n order × Covers n order × Sorted edges order

NoDup order   = (i j x : ℕ) → get_elem? order i ≡ Some x → get_elem? order j ≡ Some x → i ≡ j
Below n order = (i x : ℕ) → get_elem? order i ≡ Some x → x < n
Covers n order = (v : ℕ) → v < n → mem v order ≡ true
-- For each edge (u, v), u comes before every place where v is.
Sorted edges order =
    (j v : ℕ) → get_elem? order j ≡ Some v
    → (e u : ℕ) → get_elem? edges e ≡ Some (u, v) → mem u (take j order) ≡ true

-- There is an edge from u to v.
Edge edges u v = (e : ℕ) × (get_elem? edges e ≡ Some (u, v))

-- A cycle c0 → c1 → .. → ck → c0 along edges of the graph: at least one vertex, none twice.
IsCycle edges c =
    (0 < length c)
    × ((i : ℕ) → suc i < length c → Edge edges (get_or c i 0) (get_or c (suc i) 0))
    × Edge edges (get_or c (length c - 1) 0) (get_or c 0 0)
    × NoDup c
```

(`mem x xs` is list membership as a `Bool`, defined by recursion in the same file.)

So, in words:

- **On success** the result is a permutation of `0..n` (length `n`, no duplicates, every vertex present, nothing out of range) in which, for every edge `(u, v)`, `u` appears before `v`.
- **On failure** the result is a non-empty simple cycle of the graph: no vertex appears twice, and every step is an edge in `edges`, including the step from the last vertex back to the first. A self-loop `(v, v)` gives `[v]`.
- **`no_order`**: when `toposort` fails, no topological order of the graph exists at all. This is proved once for every cycle (`cycle-excludes-order` in `proofs/Lists.antt`): along a cycle the positions in any order would have to increase forever. Together with totality this means `toposort` returns `Ok` exactly for the acyclic graphs.
- `edges_in_range` decides `InRange`, so a caller with unchecked input can test it before calling `toposort`.

The build of this crate uses no axioms, no `unproved` modules and no foreign code.

## What is not proved

- Which order is returned when several are valid. The implementation is deterministic (each round places its ready vertices in increasing order) but no contract fixes it.
- Running time and memory. The cost described above follows from the code but is not stated in a contract.
- The `#[test]` functions are proved safe by the build, but their `assert!`s are only checked when the tests run.

## Using it

Rattle has no package manager yet, so depend on this repository as a Bazel module. You need a checkout of [anthropics/rattle](https://github.com/anthropics/rattle) at commit `3237c14`.

```starlark
# MODULE.bazel
bazel_dep(name = "rattle")
local_path_override(module_name = "rattle", path = "/path/to/rattle/rattle")

bazel_dep(name = "rattle_toposort")
git_override(module_name = "rattle_toposort", remote = "https://github.com/telotonet/rattle-toposort.git", branch = "main")
```

```starlark
# BUILD.bazel
load("@rattle//bazel:rules.bzl", "rattle_library")

rattle_library(name = "mine", deps = ["@rattle//library/std", "@rattle_toposort//:toposort"])
```

To check every proof in this repository on its own:

```sh
bazel build --override_module=rattle=/path/to/rattle/rattle //:toposort
```

CI does the same on each push, using a community-built toolchain image (see `.github/workflows/verify.yml`).

## Layout

- `src/lib.rt`: the code and its contracts. Besides the two public functions it has four private helpers (`blockers`, `emit_ready`, `find_cycle`, `reversed_from`), each with its own contract.
- `specs/Lib.antt`: the definitions above, and the loop invariants (`State`, `BlockInv`, `EmitInv`, `WalkInv`, `RevInv`).
- `proofs/Invariants.antt`: which invariant and measure each loop has.
- `proofs/Lists.antt`: lemmas on lists, one lemma per loop step, and `cycle-excludes-order`.
- `proofs/Lib.antt`: the answers to the goals that the default tactic leaves, mostly plumbing from the compiler's facts to the lemmas.

## License

Apache-2.0, see [LICENSE](LICENSE).
