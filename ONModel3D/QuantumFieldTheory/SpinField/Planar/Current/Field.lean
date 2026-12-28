module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Variance

/-! Positive-field estimates at the XY susceptibility threshold.

* `Field.dose_lower` is the lower bound at every integer radius.
* `Field.charge_growth` gives upper linear growth of the second-charge
  susceptibility from its relative lower power.
* Under the same history, `Field.neutral_bound` controls the neutral
  coefficient in a weak field and `Field.harmonic_window` calibrates
  the harmonic across each fixed magnetization interval.
* `Field.meeting_response` controls the finite periodic response by
  the local and exterior meeting cost.
* `Field.dose_upper` gives the matching upper bound from the same
  charge history and the single-root estimate.
* `Field.shrink` selects the inner box for first entry. -/
