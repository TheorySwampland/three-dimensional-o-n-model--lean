module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Prefix

/-! Positive-field estimates in the selected state at the XY susceptibility
threshold. `Field.dose_lower` gives the unconditional lower estimate.
`Field.test_of_history` derives the reverse estimate from relative
charge growth, harmonic calibration and the local slope inequality.
`Field.test_of_local` reduces these last two estimates to charge and
split-pair bounds and a fourth-power estimate on periodic cubes.
`Field.shrink` selects the inner box for first entry. -/
