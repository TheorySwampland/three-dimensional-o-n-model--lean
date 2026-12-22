module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Margin

/-! Combine the deterministic and outer-bridge probe losses on one residual graph. The loss is decreasing in the squared radii and can be charged at the end of a longer word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a b x : I} {p n : I → ℕ} {S : Finset I}

variable {D Y : Finset I} {m t e C : ℝ} {n k : ℕ} {P : List I → Prop}

def damage (D Y : Finset I) (m : ℝ) (p : I → ℝ) :=
  (mag g 1 D - mag g p D) + (probe g 1 D Y - probe g p D Y)/m

omit [DecidableEq I] in
theorem continuous_damage (D Y : Finset I) (m : ℝ) : Continuous (damage g D Y m) :=
  (continuous_const.sub (continuous_mag g D)).add
    ((continuous_const.sub (continuous_probe g D Y)).div_const _)

omit [DecidableEq I] in
theorem damage_nonneg (hq : 0 ≤ q) (hQ : q ≤ 1) (hm : 0 < m) (D Y : Finset I) :
    0 ≤ damage g D Y m q :=
  add_nonneg (sub_nonneg.mpr (mag_mono g hQ D))
    (div_nonneg (sub_nonneg.mpr (probe_mono g hq hQ D Y)) hm.le)

omit [DecidableEq I] in
theorem damage_anti (hr : 0 ≤ r) (h : r ≤ q) (hm : 0 < m) (D Y : Finset I) :
    damage g D Y m q ≤ damage g D Y m r :=
  add_le_add (sub_le_sub_left (mag_mono g h _) _)
    (div_le_div_of_nonneg_right (sub_le_sub_left (probe_mono g hr h ..) _) hm.le)

theorem damage_eq (hq : 0 ≤ q) (a : I) (D Y : Finset I) (m : ℝ) :
    outer g q a D (damage g D Y m) =
      row g q a D * damage g D Y m q +
      outer g q a D (fun r => mag g q D - mag g r D) +
      outer g q a D (fun r => probe g q D Y - probe g r D Y) / m := by
  simp only [outer,row,Finset.sum_mul,Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he : damage g D Y m = fun r =>
      damage g D Y m q + (mag g q D - mag g r D) + (probe g q D Y - probe g r D Y)/m := by
    funext r
    unfold damage
    ring
  have := Marked.law_finite g a b hq
  have h₁ := integrable_end g hq a b (F := fun r => mag g q D - mag g r D)
    (continuous_const.sub (continuous_mag ..))
  have h₂ := integrable_end g hq a b (F := fun r => probe g q D Y - probe g r D Y)
    (continuous_const.sub (continuous_probe ..))
  conv_lhs => rw [he]
  simp only [see]
  have ht : Integrable (fun t : History I => damage g D Y m q + (mag g q D - mag g (t 0) D))
      (Marked.law g q a b) := (integrable_const _).add h₁
  rw [integral_add ht (h₂.div_const m),
    integral_add (integrable_const _) h₁,integral_const,Marked.law_real _ _ _ hq,
    smul_eq_mul,integral_div]

variable {g}

theorem Protected.direct (h : Protected g q D P e n) (hY : Y ⊆ D)
    (hm : 0 < m) (ht : 1 ≤ t) (hk : (n:ℝ) ≤ t^(k+1)) (hC : 0 ≤ C)
    (hu : timeMoment g 1 D Y m (k+1) ≤ C * mag g 1 D) :
    (n:ℝ) * damage g D Y m q ≤ (2+C) * t * mag g 1 D := by
  have ht' := zero_lt_one.trans_le ht
  have hp := probe_price g h.nonneg h.upper D (fun _ hy => h.clean _ (hY hy))
    hm ht' k h.confined h.cost h.exit
  have hr := mul_le_mul_of_nonneg_right (tail_ratio ht' hk) (mul_nonneg hC h.mass.le)
  unfold damage
  linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ (n:ℝ)*(1/t^k) by positivity),
    mul_le_mul_of_nonneg_left h.price ht'.le,h.deterministic,
    le_mul_of_one_le_left h.mass.le ht,hr]

theorem Protected.after (h : Protected g q D P e n) (hY : Y ⊆ D)
    (hm : 0 < m) (ht : 1 ≤ t) (hk : (n:ℝ) ≤ t^(k+1)) (hC : 0 ≤ C)
    (hu : timeMoment g 1 D Y m (k+1) ≤ C * mag g 1 D)
    (hv : timeMoment g q D Y m (k+1) ≤ C * mag g q D) (a : I) :
    (n:ℝ) * outer g q a D (damage g D Y m) ≤
      (50+2*C) * t * mag g 1 D * row g q a D := by
  have ht' := zero_lt_one.trans_le ht
  have hr := row_nonneg g q a D
  have hc := cutoff g h.nonneg h.upper a D Y hm ht' k
  have hi := mul_le_mul_of_nonneg_right (tail_ratio ht' hk)
    (mul_nonneg (mul_nonneg hC h.mass.le) hr)
  have hj := mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left
    (mag_mono g h.upper D) hC)) (show 0 ≤ (n:ℝ)*(row g q a D/t^k) by positivity)
  rw [damage_eq g h.nonneg]
  simp only [div_eq_mul_inv] at hi hj hc ⊢
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n),hj,hi,h.ordinary a,
    mul_le_mul_of_nonneg_left (h.ordinary a) ht'.le,
    mul_le_mul_of_nonneg_right (h.direct hY hm ht hk hC hu) hr,
    le_mul_of_one_le_left (mul_nonneg h.mass.le hr) ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
