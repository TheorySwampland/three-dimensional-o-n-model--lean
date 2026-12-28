module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Window

/-! Positive-field estimates at the XY susceptibility threshold.

* `Field.dose_lower` is the lower bound at every integer radius.
* `Field.charge_growth` gives upper linear growth of the second-charge
  susceptibility from its relative lower power.
* Under the same history, `Field.neutral_bound` controls the neutral
  coefficient in a weak field and `Field.harmonic_window` calibrates
  the harmonic across each fixed magnetization interval.
* `Field.test_of_overlap` reduces the upper dose estimate to the
  transverse mass bound and the local meeting inequality.
* `Field.shrink` selects the inner box for first entry. -/
