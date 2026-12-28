module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Frame

/-! The crossing annulus and the doubly cut free volume of Fl12.
The extra layer of each activity window is included in the crossing
annulus. Both magnetic windows survive the two cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open Thermal.Ring (inner radius)
open Wall (Geometry active scale)

variable {B K n : ℕ} {p : Wall.Pair}

def annulus (B K n : ℕ) : Finset Site :=
  (box (B * n + 1)).filter fun x => inner B K * n / B ≤ ‖x‖ + 1

def cutBox (B K n : ℕ) : Finset Site :=
  box (16 * B * n) \ box ⌊inner B K / (8 * B : ℝ) * n⌋₊

theorem radius_lt (hg : Geometry p B K n) : (radius B K n : ℝ) < n := by
  have hk : (1 : ℝ) ≤ K := by
    have := hg.size
    exact_mod_cast (by omega : 1 ≤ K)
  have h := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (radius B K n)) hk
  linarith only [hg.fits.outside, h, Nat.cast_nonneg (α := ℝ) n]

theorem inner_steps (hg : Geometry p B K n) : 2 ≤ inner B K * n := by
  have h := Nat.le_floor_iff (mul_nonneg (Ring.inner_pos hg.collar hg.size).le
    (Nat.cast_nonneg n)) |>.mp hg.fits.inner_steps
  exact_mod_cast h

theorem inner_small (hg : Geometry p B K n) : inner B K * n < (radius B K n : ℝ) := by
  linarith only [inner_steps hg, hg.fits.inside]

theorem active_annulus (hg : Geometry p B K n) (e : Bool) :
    active B K n e ⊆ annulus B K n := by
  intro x hx
  obtain ⟨hb, hl, _⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hb, le_trans ?_ hl⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  cases e
  · exact le_rfl
  · simpa only [scale, ite_true, one_mul] using ((inner_small hg).trans (radius_lt hg)).le

theorem annulus_subset (hg : Geometry p B K n) :
    annulus B K n ⊆ cutBox B K n := by
  intro x hx
  obtain ⟨hx, hlow⟩ := Finset.mem_filter.mp hx
  have hB := hg.collar
  have hn := hg.fits.outer_steps
  have hBn : 0 < B * n := Nat.mul_pos (by omega) (by omega)
  refine Finset.mem_sdiff.mpr ⟨Critical.Cut.box_subset ?_ hx, fun hy => ?_⟩
  · rw [mul_assoc]
    omega
  · have ht := Ring.inner_pos hg.collar hg.size
    have h₁ := (Nat.le_floor_iff (show 0 ≤ inner B K / (4 * B : ℝ) * n by positivity)).mp
      hg.steps
    rw [Nat.cast_one] at h₁
    have h₂ := (Critical.mem_box_norm.mp hy).trans (Nat.floor_le
      (show 0 ≤ inner B K / (8 * B : ℝ) * n by positivity))
    have he : inner B K * n / B = 4 * (inner B K / (4 * B : ℝ) * n) := by ring
    have he' : inner B K * n / B = 8 * (inner B K / (8 * B : ℝ) * n) := by ring
    linarith only [hlow, h₁, h₂, he, he']

theorem inner_subset (hg : Geometry p B K n) :
    sites (inner B K) n ⊆ cutBox B K n :=
  (sites_subset hg false).trans ((active_annulus hg false).trans (annulus_subset hg))

theorem outer_subset (hg : Geometry p B K n) :
    sites 1 n ⊆ cutBox B K n :=
  (sites_subset hg true).trans ((active_annulus hg true).trans (annulus_subset hg))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
end
