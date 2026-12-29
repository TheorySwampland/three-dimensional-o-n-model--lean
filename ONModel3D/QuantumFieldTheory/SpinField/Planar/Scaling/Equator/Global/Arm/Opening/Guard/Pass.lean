module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Cap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From the infinite state to the free cube

The far part of the layer is replaced by one layer of sites around a thick
neighbourhood of the tested set. Everything then lies in a fixed window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Plane (layer sample place)
open Prior (flat)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Finset Site} {m n : ℕ} {d K : ℝ} {x y : Site}

/-- Sites of a cube within a distance d of the set P. -/
def thick (m : ℕ) (P : Finset Site) (d : ℝ) : Finset Site :=
  (box m).filter fun x => ∃ y ∈ P, ‖x - y‖ ≤ d

theorem mem_thick : x ∈ thick m P d ↔ x ∈ box m ∧ ∃ y ∈ P, ‖x - y‖ ≤ d := Finset.mem_filter

theorem thick_subset (hd : 0 ≤ d) (hp : P ⊆ box m) : P ⊆ thick m P d := fun x hx =>
  mem_thick.mpr ⟨hp hx,x,hx,by simpa using hd⟩

theorem thick_box (hp : ∀ x ∈ P, ‖x‖ ≤ K) (hm : K + d + 1 ≤ m) :
    neighborhood (thick m P d) ⊆ box m := fun x hx => by
  obtain ⟨z,hz,h₁⟩ := Recovery.Block.Compact.Cut.near hx
  obtain ⟨_,y,hy,h₂⟩ := mem_thick.mp hz
  rw [dist_eq_norm] at h₁
  have h₃ := norm_sub_norm_le x z
  have h₄ := norm_sub_norm_le z y
  exact mem_box.mpr (by linarith only [h₁,h₂,h₃,h₄,hp y hy,hm])

theorem thick_far (hx : x ∈ P) (hy : y ∈ box m) (h : y ∉ thick m P d) : d ≤ ‖x - y‖ := by
  by_contra! hh
  exact h (mem_thick.mpr ⟨hy,x,hx,(norm_sub_rev y x).trans_le hh.le⟩)

theorem sites_large (ω : Circle × ℂ) (r : ℝ) : ∀ᶠ n in atTop, sites ω (Slot.D r) ⊆ layer n :=
  Plane.Limit.eventually_layer _

theorem tube (hν : IsFreeBoundaryState betaChi ν) (h : Caps ν) : Tube := by
  intro a s δ ha hu hs hδ
  obtain ⟨w,hw,h⟩ := h a (s/8) (δ/2) ha hu (by positivity) (by positivity)
  refine ⟨min w 1,lt_min hw one_pos,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with r hr h₀
  intro ω hω
  let m := ⌈3*r + 2 + s/4*r + 1⌉₊
  have hm : 3*r + 2 + s/4*r + 1 ≤ m := Nat.le_ceil _
  filter_upwards [window_bound hν (box m) (half_pos hδ),sites_large ω r,
    eventually_subset_box (box m)] with n hn hn' hb
  intro e he hew C D hC hD hc hd
  have hy : sites ω (prior r a e) ⊆ layer n :=
    (sites_mono (Slot.window_D r).bounded (fun z (hz : z ∈ prior r a e) => hz.2.1) ω).trans hn'
  have hp : ∀ x ∈ flat C, ‖x‖ ≤ 3*r + 2 := fun x hx => by
    obtain ⟨i,hi,rfl⟩ := flat_mem.mp hx
    exact bounded hω rfl (by rw [spot_place]; exact column_norm h₀.le (min_le_right ..) (hc i hi))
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
    have : 0 < s*r := by positivity
    linarith only [h₁,h₂,hxy,this]
  refine (Prior.Sheet.reduce (Finset.Subset.refl _) (hN.trans hb) (flat_box hy) hV
    (flat_box (hD.trans Finset.sdiff_subset)) hdis).trans ?_
  refine (hn _ (Finset.inter_subset_right.trans hN) _ hP _ (Finset.sdiff_subset.trans hN)).trans ?_
  have hs' : s/8*r ≤ s/4*r := mul_le_mul_of_nonneg_right (by linarith only [hs]) h₀.le
  have hh := hr ω hω e he (hew.trans (min_le_left ..))
    (flat (sites ω (prior r a e)) ∩ neighborhood V) (flat C) (neighborhood V \ V)
    (fun x hx => flat_flat _ x (Finset.mem_inter.mp hx).1) (flat_flat _) (fun x hx => ?_)
    (fun x hx => ?_) (fun x hx y hy hxy hz => ?_) fun x hx y hy => ?_
  · linarith only [hh]
  · obtain ⟨i,hi,rfl⟩ := flat_mem.mp (Finset.mem_inter.mp hx).1
    rw [spot_place]
    exact (mem_sites (window_prior r a e).bounded).mp hi
  · obtain ⟨i,hi,rfl⟩ := flat_mem.mp hx
    rw [spot_place]
    exact ⟨(hc i hi).1.trans (mul_le_mul_of_nonneg_right (min_le_left ..) h₀.le),(hc i hi).2⟩
  · refine Finset.mem_inter.mpr ⟨?_,subset_neighborhood V (mem_thick.mpr ⟨?_,y,hy,hxy.trans hs'⟩)⟩
    · rw [← lift hx]
      exact Finset.mem_image_of_mem _ ((mem_sites (window_prior r a e).bounded).mpr hz)
    exact mem_box.mpr (by linarith only [hp y hy,norm_sub_norm_le x y,hxy,hs',hm])
  obtain ⟨hy,hy'⟩ := Finset.mem_sdiff.mp hy
  exact hs'.trans (thick_far hx (hN hy) hy')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
