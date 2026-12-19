# Three-dimensional $O(N)$ model

The first goal is to determine the critical Gibbs state of the nearest-neighbor ferromagnet on $\mathbb Z^3$ for every positive integer $N$. The [two statements](research/critical-state/input/README.md) ask whether the centered free cubes converge and whether their limit is the only Gibbs state.

The repository has one Lake project. The Ising proof dependency and its statement package are pinned in the Lake manifest. Run `lake build` at its root.

* [ONModel3D/Definition.lean](ONModel3D/Definition.lean) contains the fixed definitions of the spin system. The [one-component lemmas](ONModel3D/Definition/Ising.lean) identify the single-site law and bond interaction with those of the Ising model.
* `ONModel3D/` also contains proofs organized by mathematical subject.
* [Critical state](research/critical-state/ENTRY.md) records the proof tasks, sources and progress.
