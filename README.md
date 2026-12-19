# Three-dimensional $O(N)$ model

We study the phases and long-distance fluctuations of the nearest-neighbor ferromagnet on $\mathbb Z^3$ for every positive integer $N$. The four targets range from critical Gibbs states to the massless fields in an ordered phase.

The repository has one Lake project. The Ising proof dependency and its statement package are pinned in the Lake manifest. Run `lake build` at its root.

* [ONModel3D/Definition.lean](ONModel3D/Definition.lean) contains the fixed definitions of the spin system. The [one-component lemmas](ONModel3D/Definition/Ising.lean) identify the single-site law and bond interaction with those of the Ising model.
* [Critical state](research/critical-state/ENTRY.md) asks whether centered free cubes converge and whether their limit is the only critical Gibbs state.
* [Phase diagram and infrared limit](research/phase-diagram/ENTRY.md) asks which homogeneous phases occur and how they fluctuate at large distances.
