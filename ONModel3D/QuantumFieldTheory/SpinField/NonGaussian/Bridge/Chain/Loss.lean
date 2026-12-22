module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Exit

/-! A single exit estimate controls the loss of any fixed number of ordered chains. No lower bound on the exterior response enters the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a b x : I} {p n : I → ℕ} {S : Finset I}

open scoped Classical
variable {w : I → ℝ} {P : List I → Prop} {e : ℝ}

theorem window_cost (hw : 0 ≤ w)
    (h : ∀ a b, w a ≠ 0 → w b ≠ 0 →
      ENNReal.ofReal (response g 1 a b) ≤ kept g P a b + ENNReal.ofReal e) :
    windowMass g (fun u => ¬P u) w ≤ ENNReal.ofReal ((∑ a, w a)^2 * e) := by
  have hs : 0 ≤ ∑ a, w a := Finset.sum_nonneg fun i _ => hw i
  rw [windowMass,sq,mul_assoc,ENNReal.ofReal_mul hs,ENNReal.ofReal_mul hs,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : w a = 0
  · simp [ha]
  refine mul_le_mul_right (Finset.sum_le_sum fun b _ => ?_) _
  by_cases hb : w b = 0
  · simp [hb]
  exact mul_le_mul_right (kept_gap g P (h a b ha hb)) _

theorem family_loss (hw : 0 ≤ w) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hp : ∀ u : List I, P u → ∀ i ∈ u, q i = 1)
    (h : ∀ a b, w a ≠ 0 → w b ≠ 0 →
      ENNReal.ofReal (response g 1 a b) ≤ kept g P a b + ENNReal.ofReal e)
    (he : 0 ≤ e) (k : ℕ) :
    family g w (k+1) 1 ≤ family g w (k+1) q +
      ((k:ℝ)+1) * variance g w 1 ^ k * ((∑ a, w a)^2 * e) := by
  have hc : Stays (select P (mix g w w)) q :=
    fun u hn => hp u (by by_contra hm; exact hn (ite_eq_right hm))
  have hb := loss g hc (split_select P (mix g w w)) hq hQ (mix_cap g hw) k
  rw [iterate_div g hw _ zero_le_one le_rfl,iterate_div g hw _ hq hQ,clip_eq,
    mul_comm (Z g 1),ENNReal.mul_div_cancel_right (Z_pos g 1).ne' (Z_top g 1)] at hb
  have hv := variance_nonneg g hw 1
  have hn := family_nonneg g hw (k+1) q
  refine (ENNReal.ofReal_le_ofReal_iff (add_nonneg hn (by positivity))).mp ?_
  refine hb.trans ((add_le_add le_rfl
    (mul_le_mul_right (window_cost g hw h) _)).trans_eq ?_)
  rw [ENNReal.ofReal_add hn (by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ ((k:ℝ)+1)*variance g w 1 ^ k),
    ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ k+1),ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_pow hv,ENNReal.ofReal_natCast,ENNReal.ofReal_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
