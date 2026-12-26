module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! Right supporting functions give an integral bound without differentiating
a choice of optimizers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory Set Filter
open scoped Topology

/-- A differentiable lower support on the right of `x`, with slope at least `k`. -/
def SupportedAt (f : ℝ → ℝ) (x k : ℝ) : Prop :=
  ∃ (g : ℝ → ℝ) (d : ℝ), HasDerivAt g d x ∧ g x = f x ∧
    (∀ y, x ≤ y → g y ≤ f y) ∧ k ≤ d

variable {f F D : ℝ → ℝ} {x k a b : ℝ}

theorem SupportedAt.slope (h : SupportedAt f x k) (r : ℝ) (hr : -k < r) :
    ∃ᶠ z in 𝓝[>] x, slope (fun t => -f t) x z < r := by
  obtain ⟨g, d, hd, he, hl, hk⟩ := h
  have ht := (hasDerivAt_iff_tendsto_slope.mp hd.neg).mono_left (nhdsGT_le_nhdsNE x)
  refine Eventually.frequently ?_
  filter_upwards [ht.eventually (gt_mem_nhds ((neg_le_neg hk).trans_lt hr)),
    self_mem_nhdsWithin] with y hy hxy
  refine lt_of_le_of_lt ?_ hy
  rw [slope_def_field, slope_def_field, Pi.neg_apply, Pi.neg_apply, he]
  exact div_le_div_of_nonneg_right
    (sub_le_sub (neg_le_neg (hl y (le_of_lt hxy))) le_rfl) (sub_nonneg.mpr (le_of_lt hxy))

/-- Compare a continuous function with a differentiable one using right supports
at interior points only. -/
theorem sub_le_of_supported (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hD : ∀ x, HasDerivAt F (D x) x) (hs : ∀ x ∈ Ioo a b, SupportedAt f x (D x)) :
    F b - F a ≤ f b - f a := by
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt
  have hi (c : ℝ) (h : c ∈ Ioo a b) : F b - F c ≤ f b - f c := by
    let B (x : ℝ) := F c - f c - F x
    have hd (x : ℝ) : HasDerivAt B (-D x) x := (hD x).const_sub _
    have h1 := image_le_of_liminf_slope_right_le_deriv_boundary
      (f := fun x => -f x) (a := c) (b := b) (B := B) (B' := fun x => -D x)
      (hc.neg.mono (Icc_subset_Icc_left h.1.le)) (by unfold B; linarith)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => (hs x ⟨h.1.trans_le hx.1, hx.2⟩).slope) (right_mem_Icc.mpr h.2.le)
    dsimp only [B] at h1
    linarith
  have ha : a ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact left_mem_Icc.mpr hab.le
  exact ContinuousWithinAt.closure_le ha (continuousWithinAt_const.sub hF.continuousWithinAt)
    (continuousWithinAt_const.sub ((hc a (left_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self)) hi

theorem integral_le_sub_of_supported (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : Continuous D) (hs : ∀ x ∈ Ioo a b, SupportedAt f x (D x)) :
    (∫ x in a..b, D x) ≤ f b - f a := by
  have h (x : ℝ) : HasDerivAt (fun t => ∫ y in a..t, D y) (D x) x :=
    intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable _ _)
      hd.stronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt
  simpa only [intervalIntegral.integral_same, sub_zero] using sub_le_of_supported hab hc h hs

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
