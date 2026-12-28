module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Record

/-! Whole-lattice splitting in the moving-temperature window. A
single inner charge record suffices to start the estimate. Locating
the maximum of the charge envelope then removes this restriction
and supplies the split field of the linear bridge estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split

open Newton.Contact (Roots)

variable {D c K : ℝ} {L : ℕ}

/-- Separate the two arms for every sufficiently separated pair of
scales, with any prescribed positive macroscopic margin. -/
theorem full (ht : Current.BoundedTwist) (hd : Density D c) (hc : 0 < c)
    (hL : 4 ≤ L) (hK : 0 ≤ K) (hr : Roots D K L) : ArmSplit D :=
  (atRecord hc hd).full ht hd hc hL hK hr

theorem linear (ht : Current.BoundedTwist) (hd : Density D c) (hc : 0 < c)
    (hL : 4 ≤ L) (hK : 0 ≤ K) (hr : Roots D K L) : Nonempty (Linear.Input D) :=
  (full ht hd hc hL hK hr).linear_of_density ht hd hc hL hK hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split
