module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Count.Tangent

/-! The high counts in the shifted graph are paid by the pressure at twice the tilt and a small volume error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Count

open Finset
open Leaf (Side)
variable {V E : Type} [Fintype V] [Fintype E]
  {k c : Side E → ℝ} {B L K : ℝ}

theorem hasSum_high (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ) (B : ℝ) :
    HasSum (fun n => Chain.law u v k (Crossing.step c) t n * high B n)
      (∑ i, Crossing.tail u v k c t {i} (B / 48)) := by
  refine (hasSum_sum (s := univ) fun i _ =>
    Crossing.hasSum_tail u v hk hc t {i} (B / 48)).congr_fun fun n => ?_
  rw [high, mul_sum]

theorem scalar_le {R A X P Y : ℝ} (hL : 0 < L) (hr : 1 ≤ R) (ha : A ≤ Real.exp Y)
    (h : R * (L / 2 * X + 1 * (2 - (P + Y))) ≤ 1 + A / Real.exp Y) :
    X ≤ 2 / L * (P + Y) := by
  have h₀ := (div_le_one (Real.exp_pos _)).mpr ha
  have h₁ : L / 2 * X + 1 * (2 - (P + Y)) ≤ 2 :=
    le_of_mul_le_mul_left (by linarith only [h, hr, h₀]) (one_pos.trans_le hr)
  rw [div_mul_eq_mul_div, le_div_iff₀ hL]
  linarith only [h₁]

theorem bound (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ)
    (hL : 0 < L) (hr : ∀ i, k i ≤ K) (hK : K * Real.exp L ≤ L * B / 192) :
    (∑ i, Crossing.tail u v k c t {i} (B / 48)) ≤
      2 / L * (Chain.gain u v k (Crossing.step c) (fun e => 2 * t e) +
        Fintype.card (Side E) * Real.exp (-(L * B / 192))) := by
  have hc' := Crossing.step_nonneg hc
  obtain ⟨A, hA, ha⟩ := moment u v hk hc' hL hr hK
  apply scalar_le hL (Chain.one_le_ratio u v hk hc' t) ha
  have hl := ((hasSum_high u v hk hc t B).mul_left (L / 2)).add
    ((Chain.hasSum_law u v hk hc' t).mul_right
      (2 - (Chain.gain u v k (Crossing.step c) (fun e => 2 * t e) + loss E B L)))
  have hu := (Chain.hasSum_law u v hk hc' (fun e => 2 * t e)).add
    (hA.div_const (Real.exp (loss E B L)))
  refine hasSum_le (fun n => ?_) (hl.mul_left (Chain.ratio u v k (Crossing.step c) t)) hu
  rw [mul_left_comm (L / 2), ← mul_add]
  exact point u v hk hc' t hL B n

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Count
end
