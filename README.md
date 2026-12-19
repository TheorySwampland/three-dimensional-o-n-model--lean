# Three-dimensional $O(N)$ model

We study the phases and long-distance fluctuations of the nearest-neighbor ferromagnet on $\mathbb Z^3$ for every positive integer $N$. The four targets range from critical Gibbs states to the massless fields in an ordered phase.

The repository has one Lake project. The Ising proof dependency and its statement package are pinned in the Lake manifest. Run `lake build` at its root.

* [ONModel3D/Definition.lean](ONModel3D/Definition.lean) contains the fixed definitions of the spin system. The [one-component lemmas](ONModel3D/Definition/Ising.lean) identify the single-site law and bond interaction with those of the Ising model.
* [Critical state](research/critical-state/ENTRY.md) asks whether centered free cubes converge and whether their limit is the only critical Gibbs state.
* [Phase diagram and infrared limit](research/phase-diagram/ENTRY.md) asks which homogeneous phases occur and how they fluctuate at large distances.

## Reusing Ising proofs

The [Ising declaration index](https://github.com/TheorySwampland/three-dimensional-ising--lean-index/blob/c47a9adffd2f61373152444f8d672af20af9bead/README.md#usage) searches the development checkout. With the sibling data repository installed, run this from the project root.

```sh
../../Data/three-dimensional-ising--lean-index/lean-find --batch -n 1 \
  'IsingI.exists_unique_critical_free_state' 'IsingI.plusMagnetization_zero' \
  'plusMagnetizationLimit_eq_zero_of_lt_criticalBeta' 'mem_plusBoxBonds'
```

The [pinned release](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/blob/556d5061f6ba8ddf87e684cc077620ae24f5ca06/IsingI/Gibbs/Uniqueness.lean#L135) also contains Gibbs results absent from the indexed development revision. Search the resolved Lake package for those declarations. With the default checkout layout, the command is

```sh
rg -n 'theorem (free_isGibbs|unique)\b' .lake/packages/three_dimensional_ising_model_lean/IsingI/Gibbs
```

Check each candidate in its actual imports with `#check @IsingI.Gibbs.unique` and `#print axioms IsingI.Gibbs.unique`, for example. The identification of the two spin spaces, finite-volume laws and critical thresholds is part of the proof when passing to $N=1$.
