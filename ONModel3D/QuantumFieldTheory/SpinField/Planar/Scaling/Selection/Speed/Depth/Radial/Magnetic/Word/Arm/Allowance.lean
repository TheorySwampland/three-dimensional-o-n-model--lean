module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Reserve the full graph price out of an exponential refinement
error by increasing the linear depth. A bounded initial interval can be
estimated using only the coarse graph bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm

open Filter Network Meet.Weight
open Finset Real

variable {κ : Type*} {F : Flow.Frame κ} {C H q c ε : ℝ}

theorem price_pos (hC : 1 ≤ C) (hq : 0 < q) (t : F.Tone) : 0 < Layer.price F C q t :=
  mul_pos (pow_pos (zero_lt_one.trans_le hC) _) (pow_pos hq _)

theorem price_floor (hC : 1 ≤ C) (hq : 0 < q) (t : F.Tone) :
    exp (-(|log q| * F.size t)) ≤ Layer.price F C q t := by
  let m := Flow.count t.val.val.2
  have hm : (m:ℝ) ≤ F.size t := Layer.count_le t
  refine le_trans ?_ (le_mul_of_one_le_left (pow_nonneg hq.le m) (one_le_pow₀ hC))
  rw [← exp_log (pow_pos hq m),log_pow,exp_le_exp,neg_le,← mul_neg,mul_comm]
  exact mul_le_mul (neg_le_abs _) hm (Nat.cast_nonneg m) (abs_nonneg _)

theorem allowance (F : Flow.Frame κ) (hC : 1 ≤ C) (hq : 0 < q) (hc : 0 < c) (H : ℝ) :
    ∃ D ≥ (1:ℝ), ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start D (F.size t),
      exp (H * F.size t - c*j) ≤ exp (-(c/2) * j) * Layer.price F C q t := by
  let D := max 1 ((H + |log q|) / (c/2))
  refine ⟨D,le_max_left _ _,fun t j hj => ?_⟩
  have hd : (H + |log q|) / (c/2) ≤ D := le_max_right _ _
  have h₀ : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
  have h₁ : (H + |log q|) * F.size t ≤ (j:ℝ) * (c/2) := by
    rw [← div_le_iff₀ (half_pos hc),mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right hd (F.size_nonneg t)).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) h₀).trans
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr hj)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (price_floor hC hq t) (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith only [h₁]

theorem reserve (F : Flow.Frame κ) (hq : 0 < q) (hc : 0 < c) :
    ∃ D ≥ (1:ℝ), ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start D (F.size t),
      exp (-c * j) ≤ q ^ Flow.count t.val.val.2 := by
  obtain ⟨D,hD,h⟩ := allowance F le_rfl hq hc 0
  refine ⟨D,hD,fun t j hj => ?_⟩
  have h₁ := h t j hj
  simp only [zero_mul,zero_sub,← neg_mul,Layer.price,one_pow,one_mul] at h₁
  exact h₁.trans (mul_le_of_le_one_left (pow_nonneg hq.le _)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (half_pos hc).le) (Nat.cast_nonneg j))))

theorem early (hC : 1 ≤ C) (hq : 0 < q) (hH : 0 ≤ H)
    {j J : ℕ} (t : F.Tone) (ht : F.size t ≤ j) (hj : j ≤ J) :
    exp (H * F.size t + ε*j) ≤
      exp ((H + |log q|)*J) * exp (ε*j) * Layer.price F C q t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (price_floor hC hq t) (by positivity))
  rw [← exp_add,← exp_add,exp_le_exp]
  have h₁ := mul_le_mul_of_nonneg_left (ht.trans (Nat.cast_le.mpr hj)) (add_nonneg hH (abs_nonneg (log q)))
  linarith only [h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm
end
