module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Family
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Local
import Mathlib.Tactic.Linarith

/-! Cut a finite volume halfway between two separated records.
Both sides may be disconnected. The entire interface stays close
to the smaller record, including on the exterior side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Collar

open Finset StatisticalMechanics Stress.Fixed.Construction
open Mesh.Root.Block (neighbor_dist)
open scoped Classical

variable {V W Λ A : Finset Site} {s : ℝ} {x y : Site}

def near (W : Finset Site) (s : ℝ) (x : Site) : Prop :=
  ∃ w ∈ W, ‖x - w‖ ≤ s

def part (Λ W : Finset Site) (s : ℝ) : Bool → Finset Site
  | false => Λ.filter fun x => ¬ near W s x
  | true => Λ.filter (near W s)

def seam (W : Finset Site) (s : ℝ) (A : Finset Site) : Finset Site :=
  A.filter fun x => near W (s + 1) x ∧ ∀ w ∈ W, s - 1 ≤ ‖x - w‖

theorem part_subset (Λ W : Finset Site) (s : ℝ) (k : Bool) :
    part Λ W s k ⊆ Λ := by
  cases k <;> exact filter_subset _ _

theorem apart (Λ W : Finset Site) (s : ℝ) :
    Pairwise fun i j => Disjoint (part Λ W s i) (part Λ W s j) := by
  intro i j hij
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact disjoint_left.mpr fun _ hx hy => (mem_filter.mp hx).2 (mem_filter.mp hy).2
  · exact disjoint_left.mpr fun _ hx hy => (mem_filter.mp hy).2 (mem_filter.mp hx).2
  · exact (hij rfl).elim

private theorem inner_neighbor (h : near W s y) (hxy : ‖x - y‖ ≤ 1)
    (hx : ¬ near W s x) (hy : y ∈ A) : y ∈ seam W s A := by
  obtain ⟨w,hw,hd⟩ := h
  refine mem_filter.mpr ⟨hy,⟨w,hw,hd.trans (le_add_of_nonneg_right zero_le_one)⟩,?_⟩
  intro z hz
  have hn : s < ‖x - z‖ := lt_of_not_ge fun h' => hx ⟨z,hz,h'⟩
  linarith only [hn, hxy, norm_sub_le_norm_sub_add_norm_sub x y z]

private theorem outer_neighbor (h : ¬ near W s y) (hxy : ‖x - y‖ ≤ 1)
    (hx : near W s x) (hy : y ∈ A) : y ∈ seam W s A := by
  obtain ⟨w,hw,hd⟩ := hx
  rw [norm_sub_rev] at hxy
  refine mem_filter.mpr ⟨hy,⟨w,hw,?_⟩,?_⟩
  · linarith only [hxy,hd,norm_sub_le_norm_sub_add_norm_sub y x w]
  intro z hz
  have hn : s < ‖y - z‖ := lt_of_not_ge fun h' => h ⟨z,hz,h'⟩
  linarith only [hn]

theorem inside (Λ W : Finset Site) (s : ℝ) (k : Bool) :
    neighborhood (part Λ W s k \ seam W s (part Λ W s k)) ∩ Λ ⊆ part Λ W s k := by
  intro x hx
  obtain ⟨hn,hΛ⟩ := mem_inter.mp hx
  by_contra ho
  obtain ⟨y,hy,hxy⟩ := neighbor_dist hn (fun h => ho (mem_sdiff.mp h).1)
  obtain ⟨hy,hb⟩ := mem_sdiff.mp hy
  cases k
  · exact hb (outer_neighbor (mem_filter.mp hy).2 hxy
      (Classical.byContradiction fun h => ho (mem_filter.mpr ⟨hΛ,h⟩)) hy)
  · exact hb (inner_neighbor (mem_filter.mp hy).2 hxy
      (fun h => ho (mem_filter.mpr ⟨hΛ,h⟩)) hy)

theorem away (hv : ∀ w ∈ W, ∀ v ∈ V, 2 * s ≤ ‖w - v‖)
    (k : Bool) (hx : x ∈ swap V W k) (hy : y ∈ seam W s A) :
    s - 1 ≤ ‖y - x‖ := by
  obtain ⟨_,⟨w,hw,hwy⟩,h⟩ := mem_filter.mp hy
  cases k
  · rw [norm_sub_rev] at hwy
    linarith only [hwy, hv w hw x hx, norm_sub_le_norm_sub_add_norm_sub w y x]
  · exact h x hx

theorem family (hs : 1 < s) (hi : V ∪ W ⊆ Λ)
    (hv : ∀ w ∈ W, ∀ v ∈ V, 2 * s ≤ ‖w - v‖) :
    WallGate.Family Λ (part Λ W s) (swap V W) (fun k => seam W s (part Λ W s k)) := by
  refine ⟨part_subset Λ W s, apart Λ W s, ?_, fun _ => filter_subset _ _, ?_, inside Λ W s⟩
  · intro k x hx
    have hxΛ := hi (swap_subset V W k hx)
    cases k
    · refine mem_filter.mpr ⟨hxΛ,?_⟩
      rintro ⟨w,hw,he⟩
      rw [norm_sub_rev] at he
      linarith only [he, hv w hw x hx, hs]
    · exact mem_filter.mpr ⟨hxΛ,x,hx,by simpa using (zero_le_one.trans hs.le)⟩
  · intro k
    refine disjoint_left.mpr fun x hx hb => ?_
    have h := away hv k hx hb
    rw [sub_self, norm_zero] at h
    linarith only [h,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Collar
end
