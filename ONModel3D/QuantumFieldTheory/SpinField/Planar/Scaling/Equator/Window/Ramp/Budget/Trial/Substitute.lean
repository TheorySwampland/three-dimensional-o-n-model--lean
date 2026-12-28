module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Perturb

/-! # Replacing one true window at a live scale

* `Substitute.row` turns the lattice estimates into a perturbation
  bound on the actual mixed history, with rejection probability at
  most `1 / N^49`.
* `Setting.level` and `Background.level` combine the perturbation with
  the wired projection, using respectively the initial spin record
  and the initial record with Gaussian observations.
* `Comparison.pair_full` and `Comparison.pair_finite` restore the
  temporarily removed Gaussian reports in the local information table.
-/
