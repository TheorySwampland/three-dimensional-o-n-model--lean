module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Prefix

/-! Positive-field estimates in the selected state at the XY susceptibility
threshold. `Field.dose_lower` gives the unconditional lower estimate.
`Field.test_of_history` derives the reverse estimate from relative
charge growth, harmonic calibration and the local slope inequality.
`Field.harmonic_dose_lower` derives the harmonic lower estimate from the
same charge growth. `Field.test_of_neutral` needs the upper neutral-charge
comparison and the fourth-power estimate on periodic cubes.
`Field.shrink` selects the inner box for first entry. -/
