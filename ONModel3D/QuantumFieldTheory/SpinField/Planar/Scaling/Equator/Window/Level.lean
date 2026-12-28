module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! Real downward crossings. A first visit to the lower level and the
last visit to the upper one before it bound a whole interval in the band.
No upper derivative bound or monotonicity is needed. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window

open Set

/-- Local lower bound on the derivative of a real table. -/
structure Slope (M : ℝ → ℝ) (l r e : ℝ) : Prop where
  cont : ContinuousOn M (Icc l r)
  diff : DifferentiableOn ℝ M (Ioo l r)
  lower : ∀ t ∈ Ioo l r, -e ≤ deriv M t

/-- First real time that a table descending from above reaches a level. -/
structure First (M : ℝ → ℝ) (l r q t : ℝ) : Prop where
  mem : t ∈ Icc l r
  hit : M t = q
  before : ∀ u ∈ Ico l t, q < M u

variable {M : ℝ → ℝ} {u v l r x y q t δ e : ℝ}

theorem Slope.mono (h : Slope M u v e) (hul : u ≤ l) (hrv : r ≤ v) : Slope M l r e :=
  ⟨h.cont.mono (Icc_subset_Icc hul hrv), h.diff.mono (Ioo_subset_Ioo hul hrv),
    fun t ht => h.lower t (Ioo_subset_Ioo hul hrv ht)⟩

/-- A drop of size d takes at least d/e units of time when e is positive. -/
theorem Slope.loss (h : Slope M l r e) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r)
    (hxy : x ≤ y) : M x - M y ≤ e * (y - x) := by
  have hg := (convex_Icc l r).mul_sub_le_image_sub_of_le_deriv h.cont
    (by rw [interior_Icc]; exact h.diff) (C := -e)
    (by rw [interior_Icc]; exact h.lower) x hx y hy hxy
  rw [neg_mul] at hg
  exact neg_le_neg_iff.mp (by simpa only [neg_sub] using hg)

private theorem level_set (h : ContinuousOn M (Icc l r)) (hlr : l ≤ r)
    (hl : q ≤ M l) (hr : M r ≤ q) :
    IsCompact (Icc l r ∩ M ⁻¹' {q}) ∧ (Icc l r ∩ M ⁻¹' {q}).Nonempty := by
  obtain ⟨x, hx, hxq⟩ := intermediate_value_Icc' hlr h (show q ∈ Icc (M r) (M l) from ⟨hr, hl⟩)
  exact ⟨isCompact_Icc.of_isClosed_subset
    (h.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left,
    x, hx, hxq⟩

theorem first (h : ContinuousOn M (Icc l r)) (hlr : l ≤ r)
    (hl : q ≤ M l) (hr : M r ≤ q) : ∃ t, First M l r q t := by
  obtain ⟨hc, hn⟩ := level_set h hlr hl hr
  obtain ⟨t, ⟨ht, he⟩, hmin⟩ := hc.exists_isLeast hn
  refine ⟨t, ht, he, fun u hu => lt_of_not_ge fun hle => ?_⟩
  have hu' := h.mono (Icc_subset_Icc le_rfl (hu.2.le.trans ht.2))
  obtain ⟨x, hx, hxq⟩ := intermediate_value_Icc' hu.1 hu'
    (show q ∈ Icc (M u) (M l) from ⟨hle, hl⟩)
  exact hu.2.not_ge ((hmin ⟨⟨hx.1, (hx.2.trans hu.2.le).trans ht.2⟩, hxq⟩).trans hx.2)

theorem First.le (h : First M l r q t) (hu : u ∈ Icc l t) : q ≤ M u := by
  rcases hu.2.eq_or_lt with he | hlt
  · exact (he ▸ h.hit : M u = q).ge
  exact (h.before u ⟨hu.1, hlt⟩).le

/-- Cut a large drop down to a single passage through the closed band.
The endpoints attain the two bounds exactly, even with many recrossings. -/
theorem cut (h : ContinuousOn M (Icc u v)) (huv : u ≤ v) (hδ : 0 < δ)
    (hu : q + 2 * δ ≤ M u) (hv : M v ≤ q - 2 * δ) :
    ∃ l r : ℝ, u ≤ l ∧ l ≤ r ∧ r ≤ v ∧ M l = q + 2 * δ ∧ M r = q - 2 * δ ∧
      ∀ t ∈ Icc l r, |M t - q| ≤ 2 * δ := by
  obtain ⟨r, hr⟩ := first h huv (by linarith only [hu, hδ]) hv
  have hc := h.mono (Icc_subset_Icc le_rfl hr.mem.2)
  obtain ⟨hcomp, hn⟩ := level_set hc hr.mem.1 hu (by linarith only [hr.hit, hδ])
  obtain ⟨l, ⟨hl, he⟩, hmax⟩ := hcomp.exists_isGreatest hn
  have hel : M l = q + 2 * δ := he
  refine ⟨l, r, hl.1, hl.2, hr.mem.2, hel, hr.hit, fun t ht => abs_le.mpr ⟨?_, ?_⟩⟩
  · have hlo := hr.le (u := t) ⟨hl.1.trans ht.1, ht.2⟩
    linarith only [hlo]
  · by_contra! hhi
    obtain ⟨x, hx, hxq⟩ := intermediate_value_Icc' ht.2
      (hc.mono (Icc_subset_Icc (hl.1.trans ht.1) le_rfl))
      (show q + 2 * δ ∈ Icc (M r) (M t) from
        ⟨by linarith only [hr.hit, hδ], by linarith only [hhi]⟩)
    have hxl : x ≤ l := hmax ⟨⟨(hl.1.trans ht.1).trans hx.1, hx.2⟩, hxq⟩
    have htl := le_antisymm (hx.1.trans hxl) ht.1
    rw [htl, hel] at hhi
    linarith only [hhi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window
