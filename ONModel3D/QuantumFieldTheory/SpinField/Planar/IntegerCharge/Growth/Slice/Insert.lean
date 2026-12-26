module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice.Opposite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice.Upper
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Exchange
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Cauchy–Schwarz on the cell and the annulus transfers the two-point
lower bounds to the four-point sum with the desired orientation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice

open History NonGaussian NonGaussian.Threshold NonGaussian.Bridge
open NonGaussian.Long.Outward NonGaussian.Relative.Probe

variable {ν : State} {L R : ℕ} {d δ : ℝ} {U E : Finset Site} {y : Site}

private theorem overlap (hν : IsFreeBoundaryState betaChi ν) (U E : Finset Site) (y : Site) :
    (∑ x ∈ U, ∑ z ∈ E, twoPoint ν x * twoPoint ν (y-z)) ^ 2 ≤
      (∑ x ∈ U, ∑ z ∈ E, fourPoint ν 0 z x y) *
        ∑ x ∈ U, ∑ z ∈ E, fourPoint ν 0 y x z := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul U
    (fun _ _ => Finset.sum_nonneg fun _ _ => four_nonneg hν ..)
    (fun _ _ => Finset.sum_nonneg fun _ _ => four_nonneg hν ..) ?_
  intro x _
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul E
    (fun _ _ => four_nonneg hν ..) (fun _ _ => four_nonneg hν ..)
    (fun z _ => opposite hν x y z)

private theorem overlap_lower (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < R)
    (hd : 0 < d) (hδ : 0 < δ) (hg : d * boxDensity ν R ≤ axial ν (3*multiplier L*R))
    (hu : U ⊆ box (8*R)) (hy : y ∈ box (8*R)) (he : E ⊆ ringSites L R)
    (hs : δ * (R:ℝ)^3 ≤ E.card) (hh : Large R U) :
    δ * d^2 / 4 * boxSum ν R ^ 2 ≤ ∑ x ∈ U, ∑ z ∈ E, twoPoint ν x * twoPoint ν (y-z) := by
  have h0 : (0 : Site) ∈ box (L*R) := by rw [Critical.mem_box_norm, norm_zero]; positivity
  have hp := boxDensity_pos hν hr
  have hlow (x : Site) (hx : x ∈ U) (z : Site) (hz : z ∈ E) :
      (d * boxDensity ν R)^2 ≤ twoPoint ν x * twoPoint ν (y-z) := by
    have h₁ := away hν hg (hu hx) h0
    rw [sub_zero] at h₁
    rw [sq]
    exact mul_le_mul h₁ (away hν hg hy (Finset.mem_filter.mp (he hz)).1)
      (mul_pos hd hp).le (twoPoint_nonneg hν _)
  have hsum := Finset.sum_le_sum fun x hx => Finset.sum_le_sum (hlow x hx)
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hl : (R:ℝ)^3 / 4 * (δ * (R:ℝ)^3 * (d * boxDensity ν R)^2) ≤
      (U.card:ℝ) * ((E.card:ℝ) * (d * boxDensity ν R)^2) :=
    mul_le_mul hh (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) (by positivity) (by positivity)
  refine le_trans (le_of_eq ?_) (hl.trans hsum)
  unfold boxDensity
  field_simp

theorem inserted (hν : IsFreeBoundaryState betaChi ν) (L : ℕ) (hd : 0 < d) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {R : ℕ} {U E : Finset Site} {y : Site},
      0 < R → d * boxDensity ν R ≤ axial ν (3*multiplier L*R) →
      U ⊆ box (8*R) → y ∈ box (8*R) → E ⊆ ringSites L R →
      δ * (R:ℝ)^3 ≤ E.card → Large R U →
      c * boxSum ν R ^ 2 ≤ ∑ x ∈ U, ∑ z ∈ E, fourPoint ν 0 z x y := by
  obtain ⟨C, hC, hupper⟩ := upper hν L
  refine ⟨(δ * d^2 / 4)^2 / C, by positivity, ?_⟩
  intro R U E y hr hg hu hy he hs hh
  have hX := boxSum_pos hν R
  have hlow := overlap_lower hν hr hd hδ hg hu hy he hs hh
  have hpos : 0 ≤ ∑ x ∈ U, ∑ z ∈ E, fourPoint ν 0 z x y :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => four_nonneg hν ..
  apply le_of_mul_le_mul_right _ (show 0 < C * boxSum ν R ^ 2 by positivity)
  refine le_trans (le_of_eq ?_) ((pow_le_pow_left₀ (by positivity) hlow 2).trans
    ((overlap hν U E y).trans (mul_le_mul_of_nonneg_left (hupper hr hu hy he) hpos)))
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice
