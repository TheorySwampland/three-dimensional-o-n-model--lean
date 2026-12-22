module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Triangle.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! From the annular mass in `spectrum/transfer.md` (4) to the
good sites in (5). The common response used throughout the argument
is the response at the actual, arbitrarily distant background end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward

open MeasureTheory Threshold StatisticalMechanics

/-- Here V is the inner volume R³, a is X_R/R³, and b is the square root
of the charge-two axial correlation. The constants concern one shell. -/
structure Annulus (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Finset Site)
    (V a b l A c : ℝ) : Prop where
  card : (S.card : ℝ) ≤ A * V
  lower : ∀ u ∈ S, l * a ≤ twoPoint ν u
  upper : ∀ u ∈ S, twoPoint ν u ≤ A * a
  pair : ∀ u ∈ S, ∀ w ∈ S, Bridge.fourPoint ν 0 0 u w ≤ A * a * b
  mass : c * V^2 * a * b ≤ ∑ u ∈ S, ∑ w ∈ S, Bridge.fourPoint ν 0 0 u w

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Finset Site} {V a b l A c : ℝ}

theorem background_pos_or_zero (hν : IsFreeBoundaryState betaChi ν) (y u v : Site) :
    0 ≤ Bridge.background ν y u v := by
  rw [free_unique hν free_at_chi]
  exact Bridge.background_nonneg betaChi_pos _ _ _

theorem same_sign (hν : IsFreeBoundaryState betaChi ν) (y u w : Site) :
    |Bridge.background ν y 0 u * twoPoint ν w - Bridge.background ν y 0 w * twoPoint ν u| ≤
      Bridge.fourPoint ν 0 0 u w ∧
    Bridge.fourPoint ν 0 0 u w ≤
      Bridge.background ν y 0 u * twoPoint ν w + Bridge.background ν y 0 w * twoPoint ν u := by
  rw [free_unique hν free_at_chi]
  exact Bridge.Arm.finite_sink_triangle betaChi_pos w u y

namespace Annulus

theorem card_lower (hs : Annulus ν S V a b l A c)
    (hv : 0 < V) (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) :
    c / A^2 * V ≤ S.card := by
  have h := hs.mass.trans (Finset.sum_le_sum fun u hu => Finset.sum_le_sum (hs.pair u hu))
  simp only [Finset.sum_const,nsmul_eq_mul] at h
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < V * a * b by positivity)
  refine le_trans (by ring : c * V * (V * a * b) = c * V^2 * a * b).le (h.trans ?_)
  calc
    _ ≤ (S.card : ℝ) * (A * V * (A * a * b)) := by gcongr; exact hs.card
    _ = _ := by ring

/-- Sum the same-sign triangle over both legs before choosing good sites. -/
theorem total (hs : Annulus ν S V a b l A c) (hν : IsFreeBoundaryState betaChi ν)
    (hv : 0 < V) (ha : 0 < a) (hA : 0 < A) (y : Site) :
    c / (2 * A^2) * V * b ≤ ∑ u ∈ S, Bridge.background ν y 0 u := by
  let f := Bridge.background ν y 0
  have hf (u : Site) : 0 ≤ f u := background_pos_or_zero hν _ _ _
  have h := hs.mass.trans (Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun w hw =>
    (same_sign hν y u w).2.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hs.upper w hw) (hf u))
      (mul_le_mul_of_nonneg_left (hs.upper u hu) (hf w))))
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    ← Finset.sum_mul,← Finset.mul_sum] at h
  have hfS : 0 ≤ ∑ u ∈ S, f u := Finset.sum_nonneg fun u _ => hf u
  apply le_of_mul_le_mul_left _ (show 0 < 2 * A^2 * V * a by positivity)
  calc
    _ = c * V^2 * a * b := by field_simp
    _ ≤ 2 * S.card * (∑ u ∈ S, f u) * (A * a) := h.trans_eq (by unfold f; ring)
    _ ≤ 2 * (A * V) * (∑ u ∈ S, f u) * (A * a) := by gcongr; exact hs.card
    _ = _ := by unfold f; ring

/-- If one point has low response, the other half of the triangle
controls every response. No such bound is imposed in the all-good case. -/
theorem upper_of_low (hs : Annulus ν S V a b l A c) (hν : IsFreeBoundaryState betaChi ν)
    (ha : 0 < a) (hl : 0 < l) {t : ℝ} {y w : Site}
    (hw : w ∈ S) (h : Bridge.background ν y 0 w < t * b) (u : Site) (hu : u ∈ S) :
    Bridge.background ν y 0 u ≤ ((1 + t) * A / l) * b := by
  have ht := (le_abs_self _).trans ((same_sign hν y u w).1.trans (hs.pair u hu w hw))
  apply le_of_mul_le_mul_right _ (mul_pos hl ha)
  calc
    _ ≤ Bridge.background ν y 0 u * twoPoint ν w :=
      mul_le_mul_of_nonneg_left (hs.lower w hw) (background_pos_or_zero hν _ _ _)
    _ ≤ A * a * b + Bridge.background ν y 0 w * twoPoint ν u := sub_le_iff_le_add.mp ht
    _ ≤ A * a * b + t * b * (A * a) := add_le_add_right
      (mul_le_mul h.le (hs.upper u hu) (twoPoint_nonneg hν _)
        ((background_pos_or_zero hν _ _ _).trans h.le)) _
    _ = _ := by field_simp

/-- A uniform fraction of V, valid simultaneously for *every* remote
end. The set of good sites may change with the end. -/
theorem many (hν : IsFreeBoundaryState betaChi ν)
    (hl : 0 < l) (hA : 0 < A) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : Finset Site) (V a b : ℝ), 0 < V → 0 < a → 0 < b →
      Annulus ν S V a b l A c → ∀ y : Site, ∃ E ⊆ S,
        δ * V ≤ E.card ∧ ∀ u ∈ E, δ * b ≤ Bridge.background ν y 0 u := by
  let t := c / (4 * A^3)
  let B := (1 + t) * A / l
  have ht : 0 < t := by unfold t; positivity
  have hB : 0 < B := by unfold B; positivity
  let δ := min t (min (c / A^2) (c / (4 * A^2 * B)))
  have hd : δ ≤ t := min_le_left _ _
  refine ⟨δ,by unfold δ; positivity,fun S V a b hv ha hb hs y => ?_⟩
  by_cases h : ∀ u ∈ S, t * b ≤ Bridge.background ν y 0 u
  · refine ⟨S,Finset.Subset.refl _,?_,fun u hu =>
      (mul_le_mul_of_nonneg_right hd hb.le).trans (h u hu)⟩
    exact (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) hv.le).trans (hs.card_lower hv ha hb hA)
  push Not at h
  obtain ⟨w,hw,hw'⟩ := h
  let E := S.filter (fun u => t * b ≤ Bridge.background ν y 0 u)
  have hE : E ⊆ S := Finset.filter_subset _ _
  refine ⟨E,hE,?_,fun u hu =>
    (mul_le_mul_of_nonneg_right hd hb.le).trans (Finset.mem_filter.mp hu).2⟩
  have hf : (∑ u ∈ S, Bridge.background ν y 0 u) ≤
      (E.card : ℝ) * (B * b) + A * V * (t * b) := by
    rw [← Finset.sum_sdiff hE,add_comm]
    apply add_le_add
    · simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum
        (s := E) fun u hu => hs.upper_of_low hν ha hl hw hw' u (hE hu)
    · have hg (u : Site) (hu : u ∈ S \ E) : Bridge.background ν y 0 u ≤ t * b :=
        le_of_not_ge fun h => (Finset.mem_sdiff.mp hu).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1,h⟩)
      refine (Finset.sum_le_sum hg).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hs.card) (by positivity)
  have hsum := (hs.total hν hv ha hA y).trans hf
  refine (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_right _ _)) hv.le).trans ?_
  apply le_of_mul_le_mul_right _ (mul_pos hB hb)
  refine le_of_add_le_add_right (le_trans ?_ hsum)
  unfold t
  exact le_of_eq (by field_simp; ring)

end Annulus
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward
end
