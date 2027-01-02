module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Mass

/-! Use the measured second moment of the joint tilt to price an additional bounded report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still

open Finset PowerSeries WordJet TreeJet Real
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {T : Kernel Ω I} {P : Kernel Ω J}
    {f : I → Direction} {g : J → Direction} {B ε H L M : ℝ} {k j n : ℕ}

theorem square (hp : Q.price (T.join P) k 2 ≤ L^2)
    (hg : ∀ x, testNorm k 1 (g x) ≤ H) :
    ∑ z, Q.charge (T.join P) z * testNorm k 1 (Q.tilt (T.join P) z * g z.2)^2 ≤
      (L*H)^2 := by
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (sq_nonneg _))
  rw [Model.price,TreeJet.moment,sum_mul]
  refine sum_le_sum fun z _ => ?_
  rw [mul_assoc,← mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (Q.charge_nonneg ..)
  refine pow_le_pow_left₀ (apply_nonneg ..) ((map_mul_le_mul ..).trans ?_) _
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (hg _) (apply_nonneg ..)
    (add_nonneg zero_le_one (apply_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end
