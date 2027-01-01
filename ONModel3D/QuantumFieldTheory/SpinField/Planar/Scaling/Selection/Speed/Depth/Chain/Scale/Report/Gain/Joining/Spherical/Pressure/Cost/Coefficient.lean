module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Payment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One exterior assembly factor is absorbed by the nonempty family of inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Atlas Pressure.Geometry Finset Real
open scoped Classical
variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {u : Finset (Object (Cell (n*b)))} {C c B R : ℝ}

theorem coefficient {I : Type} (t : Finset I) (ht : t.Nonempty)
    (hc : 0 ≤ c) (hb : 1 ≤ B) (hr : 0 ≤ R)
    (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    c^t.card * (B * ((∏ i ∈ t, R * f i) * 2^t.card)) ≤
      ∏ i ∈ t, (c*B*R*2) * f i := by
  have h : B ≤ B^t.card := by
    simpa only [pow_one] using pow_le_pow_right₀ hb (card_pos.mpr ht : 1 ≤ t.card)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
    (mul_nonneg (prod_nonneg fun i _ => mul_nonneg hr (hf i)) (by positivity))) (by positivity)).trans_eq ?_
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,mul_pow,mul_pow,mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
