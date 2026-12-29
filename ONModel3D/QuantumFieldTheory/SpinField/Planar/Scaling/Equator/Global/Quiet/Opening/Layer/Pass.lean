module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Opening.Layer.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Pass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed neighborhood transfers the infinite-layer bound to
the free cube after reading any bounded record in the family. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening

open MeasureTheory Filter Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Arm.Opening.Guard
open Plane (layer sample place)
open Prior (flat)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R : ℝ → ℝ → Set (Set ℂ)} {s δ : ℝ}

theorem tube (hν : IsFreeBoundaryState betaChi ν) (hl : Local ν R) (hs : 0 < s) (hδ : 0 < δ) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ r : ℝ in atTop, ∀ ω : Circle × ℂ, ω.2 ∈ cell →
      ∀ᶠ n in atTop, ∀ e : ℝ, 0 < e → e ≤ w → ∀ Z ∈ R r e, Sweep.Window Z →
        sites ω Z ⊆ layer n → ∀ C D : Finset Sweep.Site,
          C ⊆ layer n \ sites ω Z → D ⊆ layer n \ sites ω Z →
          (∀ i ∈ C, position ω i ∈ Column w r) →
          (∀ i ∈ C, ∀ j ∈ D, s*r ≤ ‖position ω i - position ω j‖) →
            Prior.cmi (sample n) (flat (sites ω Z)) (flat C) (flat D) ≤ δ := by
  obtain ⟨w,hw,h⟩ := hl (s/8) (δ/2) (by positivity) (half_pos hδ)
  refine ⟨min w 1,lt_min hw one_pos,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with r hr hr₀
  intro ω hω
  let m := ⌈3*r + 2 + s/4*r + 1⌉₊
  have hm : 3*r + 2 + s/4*r + 1 ≤ m := Nat.le_ceil _
  filter_upwards [window_bound hν (box m) (half_pos hδ),
    eventually_subset_box (box m)] with n hn hbox
  intro e he hew Z hz hZ hy C D hC hD hc hd
  have hp : ∀ x ∈ flat C, ‖x‖ ≤ 3*r + 2 := fun x hx => by
    obtain ⟨i,hi,rfl⟩ := flat_mem.mp hx
    exact bounded hω rfl (by rw [spot_place]; exact column_norm hr₀.le (min_le_right ..) (hc i hi))
  have hq : 0 ≤ s/4*r := by positivity
  have hP : flat C ⊆ box m := fun x hx => mem_box.mpr (by linarith only [hp x hx,hm,hq])
  have hN := thick_box (d := s/4*r) hp hm
  have hV := thick_subset hq hP
  set V := thick m (flat C) (s/4*r) with hv
  have hdis : Disjoint (flat D) V := Finset.disjoint_left.mpr fun x hx hx' => by
    obtain ⟨_,y,hy,hxy⟩ := mem_thick.mp hx'
    obtain ⟨j,hj,rfl⟩ := flat_mem.mp hx
    obtain ⟨i,hi,rfl⟩ := flat_mem.mp hy
    have h₁ := hd i hi j hj
    have h₂ := spot_le ω (place j) (place i)
    rw [spot_place,spot_place,norm_sub_rev] at h₂
    have hsr : 0 < s*r := mul_pos hs hr₀
    linarith only [h₁,h₂,hxy,hsr]
  refine (Prior.Sheet.reduce (Finset.Subset.refl _) (hN.trans hbox) (flat_box hy) hV
    (flat_box (hD.trans Finset.sdiff_subset)) hdis).trans ?_
  refine (hn _ (Finset.inter_subset_right.trans hN) _ hP _ (Finset.sdiff_subset.trans hN)).trans ?_
  have hs' : s/8*r ≤ s/4*r := mul_le_mul_of_nonneg_right (by linarith only [hs]) hr₀.le
  have hh := hr ω hω e he (hew.trans (min_le_left ..)) Z hz
    (flat (sites ω Z) ∩ neighborhood V) (flat C) (neighborhood V \ V)
    (fun x hx => flat_flat _ x (Finset.mem_inter.mp hx).1) (flat_flat _) (fun x hx => ?_)
    (fun x hx => ?_) (fun x hx y hy hxy hz => ?_) fun x hx y hy => ?_
  · linarith only [hh]
  · obtain ⟨i,hi,rfl⟩ := flat_mem.mp (Finset.mem_inter.mp hx).1
    rw [spot_place]
    exact (mem_sites hZ.bounded).mp hi
  · obtain ⟨i,hi,rfl⟩ := flat_mem.mp hx
    rw [spot_place]
    exact ⟨(hc i hi).1.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hr₀.le),(hc i hi).2⟩
  · refine Finset.mem_inter.mpr ⟨?_,subset_neighborhood V (mem_thick.mpr ⟨?_,y,hy,hxy.trans hs'⟩)⟩
    · rw [← lift hx]
      exact Finset.mem_image_of_mem _ ((mem_sites hZ.bounded).mpr hz)
    exact mem_box.mpr (by linarith only [hp y hy,norm_sub_norm_le x y,hxy,hs',hm])
  obtain ⟨hy,hy'⟩ := Finset.mem_sdiff.mp hy
  exact hs'.trans (thick_far hx (hN hy) hy')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening
