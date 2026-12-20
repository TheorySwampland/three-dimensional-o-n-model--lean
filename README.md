# Three-dimensional $O(N)$ model

We study the phases and long-distance fluctuations of the nearest-neighbor ferromagnet on $\mathbb Z^3$ for every positive integer $N$. The five targets cover critical states, the phase diagram, the infrared limit in ordered phases and the critical spin field.

The repository has one Lake project. The Ising proofs and statements are pinned in the Lake manifest.

* [ONModel3D/Definition.lean](ONModel3D/Definition.lean) contains the fixed definitions of the spin system. The [one-component lemmas](ONModel3D/Definition/Ising.lean) identify the single-site law and bond interaction with those of the Ising model.
* [Critical state](research/critical-state/ENTRY.md) asks whether centered free cubes converge and whether their limit is the only critical Gibbs state.
* [Phase diagram and infrared limit](research/phase-diagram/ENTRY.md) asks which homogeneous phases occur and how they fluctuate at large distances.
* [Critical spin field](research/critical-spin-field/ENTRY.md) asks for a joint vector limit and a nonzero Wightman reconstruction at the bulk threshold.

## Build

The phase diagram uses the maximal correlation bound from the local `lattice-spin-system--lean` repository. With both checkouts in the same parent directory, run these commands at the root of this project.

```sh
uv run --no-project python script/prepare-maximal-correlation.py
lake build
```

For a different checkout location, pass its path to the [preparation script](script/prepare-maximal-correlation.py). Run the script once per checkout and again if the pinned revision in [lakefile.toml](lakefile.toml) changes or the staged sources are removed.

The script reads that Git revision into `.lake/input/`. It moves the lattice definition to the `MaximalCorrelation.Definition` module and adjusts its imports so the Ising package retains the `QFTInfra` module root. The declaration names and proofs are unchanged. Import `MaximalCorrelation.Bound` to use `QFTInfra.LatticeMaximalCorrelation.maximal_correlation_bound_explicit`.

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
