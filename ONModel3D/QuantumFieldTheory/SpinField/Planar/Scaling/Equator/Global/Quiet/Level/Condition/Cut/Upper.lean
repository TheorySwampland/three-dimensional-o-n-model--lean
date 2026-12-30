module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Cut.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Side
import Mathlib.Tactic.Linarith

/-! The positive-time part of the shell separates the two unmeasured
sets in the upper half of a free cube. It stays a definite fraction
of the gap away from both sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Cut

open Finset StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (place layer)
open Equator.Prior (flat Step)
open Equator.Prior.Volume (flat_union flat_time mem_layer)
open Equator.Prior.Sheet (Covered)

variable {A B Z : Finset Sweep.Site} (hA : A.Nonempty) {n : ℕ} {d : ℝ}

def lid (n : ℕ) (d : ℝ) := (surface hA (box n) d).filter fun p => 0 < p 0

theorem lid_surface : lid hA n d ⊆ surface hA (box n) d := filter_subset _ _

theorem lid_covered : Covered 3 1 (flat Z ∪ (flat A ∪ flat B) ∪ lid hA n d) := by
  have hh (x) (hx : x ∈ flat Z ∪ flat B) : x 0 = 0 :=
    (mem_union.mp hx).elim flat_time flat_time
  exact (covered (Λ := box n) (d := d) hA hh).mono
    (union_subset_union (by rw [union_right_comm,union_assoc]) (lid_surface hA))

theorem lid_dist (hd : 8 ≤ d) (hg : ∀ i ∈ A, ∀ j ∈ B, d ≤ dist (place i) (place j))
    (x : Site) (hx : x ∈ lid hA n d) (y : Site) (hy : y ∈ flat A ∪ flat B) : d/8 ≤ dist x y := by
  rcases mem_union.mp hy with ha|hb
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    rw [dist_comm]
    exact away hA hd (lid_surface hA hx) hi
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  exact beyond hA hd (lid_surface hA hx) fun j hj => hg j hj i hi

theorem barrier (hd : 8 ≤ d) (hg : ∀ i ∈ A, ∀ j ∈ B, d ≤ dist (place i) (place j))
    (hz : Disjoint Z A) (hz' : Disjoint Z B) (hab : Disjoint A B) (hu : Z ∪ A ∪ B = layer n) :
    Equator.Prior.Cut n Z A B (lid hA n d) := by
  refine ⟨hz,hz',hab,hu,(lid_surface hA).trans (filter_subset _ _),
    fun _ h => (mem_filter.mp h).2,fun i hi j hj hpath => ?_⟩
  have hlow (k) (hk : k ∈ A) : height hA (place k) < d/2-1 := by
    have h := height_le hA (place k) hk
    rw [dist_self] at h
    linarith only [hd,h]
  have hhigh (k) (hk : k ∈ B) : d ≤ height hA (place k) := by
    obtain ⟨a,ha,he⟩ := nearest hA (place k)
    rw [dist_comm] at he
    exact (hg a ha k hk).trans he
  have hs (x : Site) (ht : Relation.ReflTransGen (Step n (flat Z ∪ lid hA n d)) (place i) x) :
      height hA x < d/2-1 := by
    induction ht with
    | refl => exact hlow _ hi
    | @tail x y _ h ih =>
      have h₁ := height_step hA h.2.2
      obtain ⟨hy,h₀,hout⟩ := h.2.1
      rcases h₀.eq_or_lt with he|he
      · have hm : y ∈ flat (layer n) := mem_layer.mpr ⟨hy,he.symm⟩
        rw [← hu,flat_union,flat_union] at hm
        rcases mem_union.mp hm with hj|hj
        · rcases mem_union.mp hj with hz|ha
          · exact (hout (mem_union_left _ hz)).elim
          obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
          exact hlow _ hk
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
        linarith only [hd,ih,h₁,hhigh k hk]
      by_contra! h₂
      exact hout (mem_union_right _ (mem_filter.mpr
        ⟨(mem_surface hA).mpr ⟨hy,abs_le.mpr ⟨by linarith only [h₂],by linarith only [ih,h₁]⟩⟩,he⟩))
  linarith only [hd,hs _ hpath,hhigh j hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Cut
end
