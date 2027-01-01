module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Scalar

/-! In the degree-zero separated quotient the scalar value determines the complete sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Rank

open MvPowerSeries
open Letter.Period
open Letter.Period.Magnetic
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read read_tail maximal_series)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → MvPowerSeries ι ℝ)

set_option maxHeartbeats 900000 in
theorem sample (g : (ι → ℝ) → ℝ) (f : MvPowerSeries ι ℝ) (h : constantCoeff f = g 0) :
    Germ.sample F 0 g = Profile.reduce F 0 f := by
  have he : constantCoeff (Germ.formal g - f) = 0 := by rw [map_sub,Germ.constant,h,sub_self]
  have ht : read F 0 ((Germ.formal g - f)^(0+1)) = 0 :=
    read_tail F 0 (Ideal.pow_mem_pow (maximal_series.mpr he) _)
  rw [zero_add,pow_one,map_sub,sub_eq_zero] at ht
  exact congrArg (Separated.project F 0) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Rank
end
