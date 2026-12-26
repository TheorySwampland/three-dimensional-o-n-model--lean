module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Covariance
import Mathlib.Tactic.Positivity

/-! The original likelihood ratio is increasing. Its retained part need not
be, but the omitted part is increasing and has a bounded total increment.
This gives uniform oscillation on every interior subinterval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open MeasureTheory Set

local notation "U" => Set.Icc (0 : ℝ) 1

/-- Weighted variation with a weight vanishing at the endpoints. -/
def area (R' : ℝ → ℝ) : ℝ := ∫ r in U, r * (1-r) * R' r

/-- R is the likelihood ratio, F its low-degree part and H an upper bound on
the total variation of their difference. -/
structure Cut (R R' F F' : ℝ → ℝ) (H : ℝ) : Prop where
  full : Regular R R'
  low : Regular F F'
  pos : ∀ r ∈ U, 0 < R r
  slope : ∀ r ∈ U, 0 ≤ R' r
  discard : ∀ r ∈ U, F' r ≤ R' r
  initial : F 0 = R 0
  tail : R 1 - F 1 ≤ H

namespace Cut

variable {R R' F F' : ℝ → ℝ} {H L δ a b : ℝ}

theorem whole (h : Regular R R') (hp : ∀ r ∈ U, 0 < R r) (hm : ∀ r ∈ U, 0 ≤ R' r) :
    Cut R R' R R' 0 :=
  ⟨h,h,hp,hm,fun _ _ => le_rfl,rfl,by simp⟩

theorem mono (h : Cut R R' F F' H) : MonotoneOn R U := h.full.mono h.slope

theorem diff_mono (h : Cut R R' F F' H) : MonotoneOn (fun r => R r - F r) U :=
  (h.full.sub h.low).mono fun r hr => sub_nonneg.mpr (h.discard r hr)

theorem diff_mem (h : Cut R R' F F' H) {r : ℝ} (hr : r ∈ U) : R r - F r ∈ Icc 0 H := by
  refine ⟨?_, (h.diff_mono hr (right_mem_Icc.mpr zero_le_one) hr.2).trans h.tail⟩
  have := h.diff_mono (left_mem_Icc.mpr zero_le_one) hr hr.1
  simpa only [h.initial, sub_self] using this

theorem tail_nonneg (h : Cut R R' F F' H) : 0 ≤ H :=
  (h.diff_mem (left_mem_Icc.mpr zero_le_one)).1.trans (h.diff_mem (left_mem_Icc.mpr zero_le_one)).2

theorem area_nonneg (h : Cut R R' F F' H) : 0 ≤ area R' :=
  integral_unit_nonneg fun r hr => mul_nonneg (mul_nonneg hr.1 (sub_nonneg.mpr hr.2)) (h.slope r hr)

theorem interior (h : Cut R R' F F' H) (hd : 0 < δ) (ha : δ ≤ a) (hb : b ≤ 1-δ)
    (hab : a ≤ b) : |F b - F a| ≤ area R' / δ ^ 2 + H := by
  have ha0 := hd.le.trans ha
  have hb1 := hb.trans (sub_le_self _ hd.le)
  have hac : a ∈ U := ⟨ha0, hab.trans hb1⟩
  have hbc : b ∈ U := ⟨ha0.trans hab, hb1⟩
  have hs : Icc a b ⊆ U := Icc_subset_Icc ha0 hb1
  have hc : ContinuousOn (fun r => r * (1-r) * R' r) U :=
    (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul h.full.slope
  have hlt : R b - R a ≤ area R' / δ ^ 2 := by
    rw [le_div_iff₀ (by positivity), ← h.full.integral ha0 hb1 hab, ← integral_mul_const]
    refine le_trans (setIntegral_mono_on ((h.full.slope.mono hs).mul continuousOn_const).integrableOn_Icc
      (hc.mono hs).integrableOn_Icc measurableSet_Icc fun x hx => ?_) ?_
    · have h1 : δ ≤ x := ha.trans hx.1
      have h2 : δ ≤ 1-x := by linarith [hx.2]
      rw [mul_comm (R' x), sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 hd.le (hd.le.trans h1)) (h.slope x (hs hx))
    · refine setIntegral_mono_set hc.integrableOn_Icc ?_ (.of_forall hs)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with r hr
      exact mul_nonneg (mul_nonneg hr.1 (sub_nonneg.mpr hr.2)) (h.slope r hr)
  have hinc := h.mono hac hbc hab
  have h1 := h.diff_mem hac
  have h2 := h.diff_mem hbc
  rw [abs_le]
  constructor <;> linarith only [hlt, hinc, h1.1, h1.2, h2.1, h2.2]

/-- Extend the interior estimate using the derivative bound only on the
two boundary strips. Their coefficient will be absorbed by Markov's inequality. -/
theorem oscillation (h : Cut R R' F F' H) (hd : 0 < δ) (hd' : 2*δ ≤ 1)
    (hL : ∀ r ∈ U, |F' r| ≤ L) {x : ℝ} (hx : x ∈ U) :
    |F x - F 0| ≤ 2*δ*L + area R' / δ ^ 2 + H := by
  have h0 : (0 : ℝ) ∈ U := left_mem_Icc.mpr zero_le_one
  have hδ : δ ∈ U := ⟨hd.le, by linarith⟩
  have hL0 := (abs_nonneg _).trans (hL _ h0)
  have hp : 0 ≤ area R' / δ ^ 2 := div_nonneg h.area_nonneg (sq_nonneg _)
  rcases le_total x δ with h1 | h1
  · have h2 := h.low.diff_le hL h0 hx
    rw [sub_zero, abs_of_nonneg hx.1] at h2
    linarith only [h2, mul_le_mul_of_nonneg_left h1 hL0, mul_nonneg hd.le hL0, hp, h.tail_nonneg]
  let y := min x (1-δ)
  have hy1 : δ ≤ y := le_min h1 (by linarith)
  have hy2 : y ≤ x := min_le_left _ _
  have hy : y ∈ U := ⟨hd.le.trans hy1, hy2.trans hx.2⟩
  have h3 := h.interior hd le_rfl (min_le_right x (1-δ)) hy1
  have h4 := h.low.diff_le hL hy hx
  have h5 := h.low.diff_le hL h0 hδ
  rw [sub_zero, abs_of_pos hd] at h5
  rw [abs_of_nonneg (sub_nonneg.mpr hy2)] at h4
  have h6 : x-y ≤ δ := sub_le_comm.mpr (le_min (sub_le_self _ hd.le) (sub_le_sub hx.2 le_rfl))
  rw [abs_le] at h3 h4 h5 ⊢
  constructor <;> linarith only [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, mul_le_mul_of_nonneg_left h6 hL0]

end Cut

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
