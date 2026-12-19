# Three-dimensional $O(N)$ model

The first goal is to determine the critical Gibbs state of the nearest-neighbor ferromagnet on $\mathbb Z^3$ for every positive integer $N$. The [two statements](research/critical-state/input/README.md) ask whether the centered free cubes converge and whether their limit is the only Gibbs state.

The repository has one Lake project. Run `lake build` at its root.

* [QFTModel/ONModel3D](QFTModel/ONModel3D/Definition.lean) contains the fixed definitions of the spin system. The [one-component lemmas](QFTModel/ONModel3D/Definition/Ising.lean) identify the single-site law and bond interaction with those of the Ising model.
* `ONModel3D/` contains proofs organized by mathematical subject.
* [Critical state](research/critical-state/ENTRY.md) records the proof tasks, sources and progress.
