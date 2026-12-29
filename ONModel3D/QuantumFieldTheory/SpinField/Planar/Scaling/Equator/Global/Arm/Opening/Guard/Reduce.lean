module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Statement
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The narrow column from two readings and two islands

The outer collar is chosen first, then the inner one, and the width of
the column last. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Slot
open Plane (layer sample record)
open Prior (flat)

variable {ω : Circle × ℂ} {U Y P : Finset Sweep.Site} {r a e v w : ℝ}

/-- Unread sites within a distance v of the set P. -/
def fat (ω : Circle × ℂ) (U P : Finset Sweep.Site) (v : ℝ) : Finset Sweep.Site :=
  open Classical in U.filter fun i => ∃ j ∈ P, ‖position ω i - position ω j‖ ≤ v

theorem mem_fat {i : Sweep.Site} :
    i ∈ fat ω U P v ↔ i ∈ U ∧ ∃ j ∈ P, ‖position ω i - position ω j‖ ≤ v := by
  classical
  simp [fat]

theorem fat_subset : fat ω U P v ⊆ U := fun _ hi => (mem_fat.mp hi).1

theorem subset_fat (h : P ⊆ U) (hv : 0 ≤ v) : P ⊆ fat ω U P v := fun i hi =>
  mem_fat.mpr ⟨h hi, i, hi, by simpa using hv⟩

theorem fat_mono (h : v ≤ w) : fat ω U P v ⊆ fat ω U P w := fun _ hi => by
  obtain ⟨hu,j,hj,hd⟩ := mem_fat.mp hi
  exact mem_fat.mpr ⟨hu,j,hj,hd.trans h⟩

theorem fat_column (hr : 0 < r) (hv : v ≤ 1) (hp : P ⊆ sites ω (seam r e)) {i : Sweep.Site}
    (hi : i ∈ fat ω U P (v*r)) : position ω i ∈ Column (e+v) r := by
  obtain ⟨_,j,hj,hd⟩ := mem_fat.mp hi
  obtain ⟨hb,h₁,h₂⟩ := mem_seam.mp ((mem_sites (window_seam r e).bounded).mp (hp hj))
  have hm := (Complex.abs_im_le_norm _).trans (disk.mp hb).le
  have hx := (Complex.abs_re_le_norm _).trans hd
  have hy := (Complex.abs_im_le_norm _).trans hd
  rw [Complex.sub_re,abs_le] at hx
  rw [Complex.sub_im,abs_le] at hy
  rw [abs_le] at hm
  have hu := mul_le_mul_of_nonneg_right hv hr.le
  constructor
  · exact abs_le.mpr ⟨by linarith only [h₁,hx.1],by linarith only [h₂,hx.2]⟩
  exact abs_le.mpr ⟨by linarith only [hm.1,hy.1,hu],by linarith only [hm.2,hy.2,hu]⟩

theorem narrow (hh : Readings) (hi : Island) (ht : Tube) : Narrow layer record := by
  intro a ha hu δ hδ
  let b := a/8
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨w₀,hw₀,h₀⟩ := hi (b/4) (δ/4) (by positivity) (by positivity)
  let u := min (b/4) (w₀/2)
  have hu₀ : 0 < u := lt_min (by positivity) (by positivity)
  have hub : u ≤ b/4 := min_le_left ..
  have huw : u ≤ w₀/2 := min_le_right ..
  obtain ⟨w₁,hw₁,h₁⟩ := ht a (u/2) (δ/4) ha hu (by positivity) (by positivity)
  let t := min (u/2) (w₁/2)
  have ht₀ : 0 < t := lt_min (by positivity) (by positivity)
  have htu : t ≤ u/2 := min_le_left ..
  have htw : t ≤ w₁/2 := min_le_right ..
  obtain ⟨w₂,hw₂,h₂⟩ := hi t (δ/8) ht₀ (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min w₂ (min (w₀/2) (w₁/2)) by positivity)]
    with e he
  have he₂ : e ≤ w₂ := he.2.le.trans (min_le_left ..)
  have he₀ : e ≤ w₀/2 := he.2.le.trans ((min_le_right ..).trans (min_le_left ..))
  have he₁ : e ≤ w₁/2 := he.2.le.trans ((min_le_right ..).trans (min_le_right ..))
  have hb' : b ≤ 1 := by unfold b; linarith only [hu]
  filter_upwards [h₀,h₁,h₂,eventually_gt_atTop (0:ℝ)] with r g₀ g₁ g₂ hr
  filter_upwards [ae_mem_cell] with ω hω
  filter_upwards [g₀ ω hω,g₁ ω hω,g₂ ω hω,Plane.Limit.eventually_layer (sites ω (prior r a e))]
    with n k₀ k₁ k₂ hn
  intro P Q hp hP hQ hd
  set Y := sites ω (prior r a e)
  have hd' : ∀ i ∈ P, ∀ j ∈ Q, b*r ≤ ‖position ω i - position ω j‖ := hd
  let U := layer n \ Y
  let W := fat ω U P (u*r)
  let C := fat ω U P (t*r) \ P
  let D := fat ω U P (b/2*r) \ W
  have hwu : W ⊆ U := fat_subset
  have hpw : P ⊆ W := subset_fat hP (by positivity)
  have hcw : C ⊆ W := Finset.sdiff_subset.trans
    (fat_mono (mul_le_mul_of_nonneg_right (by linarith only [htu,hu₀]) hr.le))
  have hdu : D ⊆ U := Finset.sdiff_subset.trans fat_subset
  have far {i : Sweep.Site} (hi : i ∈ fat ω U P (b/2*r)) : i ∉ Q := by
    intro hq
    obtain ⟨_,j,hj,hz⟩ := mem_fat.mp hi
    have h := hd' j hj i hq
    rw [norm_sub_rev] at h
    have : 0 < b*r := by positivity
    linarith only [h,hz,this]
  have hub' : u*r ≤ b/2*r := mul_le_mul_of_nonneg_right (by linarith only [hub,hb]) hr.le
  have hr' := hh n Y P Q C D W hn hpw hcw hwu hdu hQ Finset.disjoint_sdiff
    Finset.disjoint_sdiff (Finset.disjoint_left.mpr fun i hi => far (fat_mono hub' hi))
    (Finset.disjoint_left.mpr fun i hi => far (Finset.mem_sdiff.mp hi).1)
  have hc : Prior.cmi (sample n) (flat Y) (flat C) (flat D) ≤ δ/4 := by
    refine k₁ e he.1 (he₁.trans (by linarith only [hw₁])) C D
      (hcw.trans hwu) hdu (fun i hi => ?_) fun i hi j hj => ?_
    · obtain ⟨h₁,h₂⟩ := fat_column hr (by linarith only [htu,hub,hb',hu₀]) hp
        (Finset.mem_sdiff.mp hi).1
      exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (by linarith only [he₁,htw]) hr.le),h₂⟩
    obtain ⟨_,k,hk,hz⟩ := mem_fat.mp (Finset.mem_sdiff.mp hi).1
    have hj' : u*r < ‖position ω j - position ω k‖ := by
      by_contra! h
      exact (Finset.mem_sdiff.mp hj).2 (mem_fat.mpr ⟨hdu hj,k,hk,h⟩)
    have h := norm_sub_le_norm_sub_add_norm_sub (position ω j) (position ω i) (position ω k)
    rw [norm_sub_rev (position ω j) (position ω i)] at h
    have := mul_le_mul_of_nonneg_right htu hr.le
    linarith only [h,hj',hz,this]
  have h₃ : record n (Y ∪ C) P ≤ δ/8 := by
    refine k₂ _ P (Finset.union_subset hn ((hcw.trans hwu).trans Finset.sdiff_subset))
      (fun i hi => ?_) (fun i hi => ?_) fun i hi j hj hz => ?_
    · refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hP hi)).1,fun h => ?_⟩
      rcases Finset.mem_union.mp h with h|h
      · exact (Finset.mem_sdiff.mp (hP hi)).2 h
      exact (Finset.mem_sdiff.mp h).2 hi
    · obtain ⟨h₁,h₂⟩ := fat_column (v := 0) hr zero_le_one hp (subset_fat hP (by simp) hi)
      exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (by linarith only [he₂]) hr.le),h₂⟩
    by_cases hy : i ∈ Y
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
    by_cases hx : i ∈ P
    · exact Finset.mem_union_right _ hx
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
      ⟨mem_fat.mpr ⟨Finset.mem_sdiff.mpr ⟨hi,hy⟩,j,hj,hz⟩,hx⟩))
  have h₄ : record n (Y ∪ D) W ≤ δ/4 := by
    refine k₀ _ W (Finset.union_subset hn (hdu.trans Finset.sdiff_subset))
      (fun i hi => ?_) (fun i hi => ?_) fun i hi j hj hz => ?_
    · refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hwu hi)).1,fun h => ?_⟩
      rcases Finset.mem_union.mp h with h|h
      · exact (Finset.mem_sdiff.mp (hwu hi)).2 h
      exact (Finset.mem_sdiff.mp h).2 hi
    · obtain ⟨h₁,h₂⟩ := fat_column hr (by linarith only [hub,hb',hb]) hp hi
      exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (by linarith only [he₀,huw]) hr.le),h₂⟩
    by_cases hy : i ∈ Y
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
    by_cases hx : i ∈ W
    · exact Finset.mem_union_right _ hx
    obtain ⟨_,k,hk,hz'⟩ := mem_fat.mp hj
    refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
      ⟨mem_fat.mpr ⟨Finset.mem_sdiff.mpr ⟨hi,hy⟩,k,hk,?_⟩,hx⟩))
    have h := norm_sub_le_norm_sub_add_norm_sub (position ω i) (position ω j) (position ω k)
    have := mul_le_mul_of_nonneg_right hub hr.le
    linarith only [h,hz,hz',this]
  linarith only [hr',hc,h₃,h₄,hδ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
