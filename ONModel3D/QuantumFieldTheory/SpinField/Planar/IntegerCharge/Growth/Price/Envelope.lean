module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Definition
import Mathlib.Topology.Order.LeftRight

/-! The weighted profile attains its maximum at a positive radius.
Enlarging the interval increases this maximum, while the normalized
envelope decreases because the original profile is antitone. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Shape

open Filter Set
open scoped Topology

variable {g : ℝ → ℝ} {r t : ℝ}

private theorem greatest (h : Shape g) (hr : 0 < r) :
    IsGreatest ((fun s => s ^ 2 * g s) '' Icc 0 r) (r ^ 2 * envelope g r) := by
  have hc : ContinuousOn (fun s => s ^ 2 * g s) (Icc 0 r) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hp
    · apply ContinuousWithinAt.mono _ (Icc_subset_Ici_self : Icc 0 r ⊆ Ici 0)
      apply continuousWithinAt_Ioi_iff_Ici.mp
      simpa only [ContinuousWithinAt, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using h.small
    exact ((continuousAt_id.pow 2).mul (h.continuous hp)).continuousWithinAt
  rw [envelope, mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')]
  exact (isCompact_Icc.image_of_continuousOn hc).isGreatest_sSup
    ((nonempty_Icc.mpr hr.le).image _)

theorem point_le (h : Shape g) (hr : 0 < r) (hrt : r ≤ t) :
    r ^ 2 * g r ≤ t ^ 2 * envelope g t :=
  (h.greatest (hr.trans_le hrt)).2 ⟨r,⟨hr.le,hrt⟩,rfl⟩

theorem le_envelope (h : Shape g) (hr : 0 < r) : g r ≤ envelope g r :=
  le_of_mul_le_mul_left (h.point_le hr le_rfl) (sq_pos_of_pos hr)

theorem envelope_pos (h : Shape g) (hr : 0 < r) : 0 < envelope g r :=
  (h.pos hr).trans_le (h.le_envelope hr)

theorem attain (h : Shape g) (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ t ≤ r ∧ r ^ 2 * envelope g r = t ^ 2 * g t := by
  obtain ⟨t,ht,he⟩ := (h.greatest hr).1
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,ht.2,he.symm⟩
  rintro rfl
  exact (mul_pos (sq_pos_of_pos hr) (h.envelope_pos hr)).ne (by simpa using he)

theorem scale (h : Shape g) (hr : 0 < r) (hrt : r ≤ t) :
    r ^ 2 * envelope g r ≤ t ^ 2 * envelope g t := by
  obtain ⟨s,hs,hsr,he⟩ := h.attain hr
  exact he.trans_le (h.point_le hs (hsr.trans hrt))

theorem envelope_anti (h : Shape g) (hr : 0 < r) (hrt : r ≤ t) :
    envelope g t ≤ envelope g r := by
  have ht := hr.trans_le hrt
  obtain ⟨s,hs,hst,he⟩ := h.attain ht
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  rw [he]
  rcases le_total s r with hsr | hrs
  · exact (h.point_le hs hsr).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrt 2) (h.envelope_pos hr).le)
  exact mul_le_mul (pow_le_pow_left₀ hs.le hst 2) ((h.anti hr hrs).trans (h.le_envelope hr))
    (h.pos hs).le (sq_nonneg _)

theorem record (h : Shape g) (hr : 0 < r) :
    ∃ u : ℝ, 0 < u ∧ u ≤ r ∧ envelope g (4*u) = g (4*u) := by
  obtain ⟨t,ht,htr,he⟩ := h.attain hr
  refine ⟨t/4,by positivity,by linarith only [htr,ht],?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  exact le_antisymm (le_of_mul_le_mul_left ((h.scale ht htr).trans_eq he)
    (sq_pos_of_pos ht)) (h.le_envelope ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Shape
