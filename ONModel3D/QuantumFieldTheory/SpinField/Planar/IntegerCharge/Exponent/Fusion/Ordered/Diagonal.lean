module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Zone
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Fee
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Uniform
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Zone

/-! Both mediators range over one compact shell. The compact product
gives a common mesh threshold, including points where labels of the
two mediators coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered

open Scaling Scaling.Collision Filter Estimate
open Gram (b)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {H p s q C B : ℝ} {P Q : Pair}

theorem diagonal (h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C)
    (hB : Budget Δ α H C B) (hP : Shell H p P) (hQ : Shell H q Q) (hs : 0 < s)
    (hps : Gap H p s) (hsq : Gap H s q) {E : Set Pair} (hc : IsCompact E)
    (he : ∀ T ∈ E, Shell H s T) :
    ∀ᶠ k in atTop, ∀ T ∈ E, ∀ U ∈ E,
      b (Gram.read ν z k) P Q T U ≤
        (1+8*ratio Δ (spread H))*B^2*fee Δ α p q*(green Δ s)^2 := by
  have hz (x : Pair × Pair) (hx : x ∈ E ×ˢ E) :=
    zone hP (he _ hx.1) (he _ hx.2) hQ hps le_rfl hsq
  have hr : 0 ≤ 1+8*ratio Δ (spread H) := by unfold ratio spread; positivity
  have hl := mul_nonneg (zero_le_one.trans hB.1) (fee_pos Δ α hP.pos hs).le
  filter_upwards [Estimate.diagonal h hb (hc.prod hc) hz] with k hk T hT U hU
  refine (hk (T,U) ⟨hT,hU⟩).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (hB.2.1 hP hs) (hB.2.2 hQ hs) (right_pos h hb (hz (T,U) ⟨hT,hU⟩)).le hl)
    hr).trans_eq ?_
  rw [mul_mul_mul_comm B, fee_mul Δ α hP.pos hs hQ.pos, sq B]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered
