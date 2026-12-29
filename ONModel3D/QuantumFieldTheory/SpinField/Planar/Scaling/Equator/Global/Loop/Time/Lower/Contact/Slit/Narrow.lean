module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Slit.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Slit.Thickening
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Join
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two small curved islands and the intervening tube control every remote reading. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit

open MeasureTheory Filter Set UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Plane (layer sample record)
open Prior (flat)
open Arm.Opening.Guard (fat mem_fat fat_subset subset_fat fat_mono)
open scoped Topology

theorem narrow {f : Curve} {U : Ultrafilter ℕ} {R : ℕ → ℝ} (hR : Tendsto R U atTop)
    (hi : Island f) (ht : Tube f U R) : Narrow f U R := by
  intro a ha hu δ hδ
  let b := a/8
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨w₀,hw₀,h₀⟩ := hi (b/4) (δ/4) (by positivity) (by positivity)
  let u := min (b/4) (w₀/4)
  have hu₀ : 0 < u := lt_min (by positivity) (by positivity)
  have hub : u ≤ b/4 := min_le_left ..
  have huw : u ≤ w₀/4 := min_le_right ..
  obtain ⟨w₁,hw₁,h₁⟩ := ht a (u/2) (δ/4) ha hu (by positivity) (by positivity)
  let t := min (u/2) (w₁/4)
  have ht₀ : 0 < t := lt_min (by positivity) (by positivity)
  have htu : t ≤ u/2 := min_le_left ..
  have htw : t ≤ w₁/4 := min_le_right ..
  obtain ⟨w₂,hw₂,h₂⟩ := hi t (δ/8) ht₀ (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min w₂ (min (w₀/2) (w₁/2)) by positivity)]
    with e he
  have he₂ : e ≤ w₂ := he.2.le.trans (min_le_left ..)
  have he₀ : e ≤ w₀/2 := he.2.le.trans ((min_le_right ..).trans (min_le_left ..))
  have he₁ : e ≤ w₁/2 := he.2.le.trans ((min_le_right ..).trans (min_le_right ..))
  have hb' : b ≤ 1 := by unfold b; linarith only [hu]
  filter_upwards [hR.eventually h₀,h₁,hR.eventually h₂,hR.eventually_gt_atTop (0:ℝ)]
    with i g₀ g₁ g₂ hr
  let r := R i
  filter_upwards [ae_mem_cell] with ω hω
  filter_upwards [g₀ ω hω,g₁ ω hω,g₂ ω hω,Plane.Limit.eventually_layer (sites ω (prior f r a e))]
    with n k₀ k₁ k₂ hn
  intro P Q hp hP hQ hd
  set Y := sites ω (prior f r a e)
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
  have hr' := Arm.Opening.Guard.readings n Y P Q C D W hn hpw hcw hwu hdu hQ Finset.disjoint_sdiff
    Finset.disjoint_sdiff (Finset.disjoint_left.mpr fun i hi => far (fat_mono hub' hi))
    (Finset.disjoint_left.mpr fun i hi => far (Finset.mem_sdiff.mp hi).1)
  have hc : Prior.cmi (sample n) (flat Y) (flat C) (flat D) ≤ δ/4 := by
    refine k₁ e he.1 (he₁.trans (by linarith only [hw₁])) C D
      (hcw.trans hwu) hdu (fun i hi => ?_) (fun j hj => ?_) fun i hi j hj => ?_
    · obtain ⟨h₁,h₂⟩ := fat_column f hr (by linarith only [htu,hub,hb',hu₀]) hp
        (Finset.mem_sdiff.mp hi).1
      exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (by linarith only [he₁,htw]) hr.le),h₂⟩
    · exact (fat_norm f hp (Finset.mem_sdiff.mp hj).1).trans
        (mul_le_mul_of_nonneg_right (show 1+b/2 ≤ 5 by linarith only [hb']) hr.le)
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
    · obtain ⟨h₁,h₂⟩ := fat_column (v := 0) f hr zero_le_one hp (subset_fat hP (by simp) hi)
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
    · obtain ⟨h₁,h₂⟩ := fat_column f hr (by linarith only [hub,hb',hb]) hp hi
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit
end
