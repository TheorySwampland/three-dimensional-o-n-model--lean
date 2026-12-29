module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Gated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Geometry
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim

/-! The intermediate shell is the complete maximum-norm layer.
A local box and its rim lie on one side of the two central points
whenever its center is far enough along a single axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open scoped Topology

variable {D S J I : Finset Site} {E : Set Site} {Z : Reading}
    {n m v w : ℕ} {C ε : ℝ}

open PhaseDiagram.Pressure (box_mem_iff)
open Stiffness.Geometry (dist_le_iff mem_move_box)
open Recovery.Block.Compact.Cut (near thick mem_thick)

variable {x y o : Site}

def surface (n : ℕ) : Finset Site :=
  (box (4*n)).filter fun x => ∃ i : Fin 3, |x i| = 4*(n:ℤ)

theorem on_surface (h : x ∈ surface n) :
    x ∈ box (4*n) ∧ ∃ i : Fin 3, |x i| = 4*(n:ℤ) := Finset.mem_filter.mp h

def Far (n : ℕ) (I : Finset Site) : Prop :=
  ∃ k : Fin 3, (∀ x ∈ collar I, 2*(n:ℤ) ≤ x k) ∨ (∀ x ∈ collar I, x k ≤ -(2*(n:ℤ)))

theorem within (hx : x ∈ collar I) : ∃ y ∈ I, dist x y ≤ 1 := by
  rcases hx with hx|hx
  · exact ⟨x,hx,by simp⟩
  exact Recovery.Block.Compact.Cut.near (Finset.mem_sdiff.mp hx).1

theorem one_step (h : dist x y ≤ 1) (k : Fin 3) : |x k - y k| ≤ 1 := by
  have ht : dist x y ≤ ((1:ℕ):ℝ) := by simpa using h
  simpa only [Nat.cast_one] using dist_le_iff.mp ht k

theorem rim_surface (hn : 0 < n) :
    rim (box (4*n-1)) ⊆ surface n := by
  intro x hx
  have h₀ : x ∉ box (4*n-1) := (Finset.mem_sdiff.mp hx).2
  obtain ⟨y,hy,hd⟩ := Recovery.Block.Compact.Cut.near (Finset.mem_sdiff.mp hx).1
  have ht (i) : |x i| ≤ 4*(n:ℤ) := by
    have := abs_le.mp (one_step hd i)
    have := (box_mem_iff _ _).mp hy i
    rw [abs_le]
    omega
  refine Finset.mem_filter.mpr ⟨(box_mem_iff _ _).mpr fun i => ?_,?_⟩
  · have := abs_le.mp (ht i)
    omega
  by_contra! h
  refine h₀ ((box_mem_iff _ _).mpr fun i => ?_)
  have := lt_of_le_of_ne (ht i) (h i)
  rw [abs_lt] at this
  omega

theorem far_cube (hm : m+1 ≤ n) (k : Fin 3) (ho : 3*(n:ℤ) ≤ |o k|) :
    Far n (move o (box m)) := by
  have ht {x} (h : x ∈ collar (move o (box m))) : |x k - o k| ≤ m+1 := by
    obtain ⟨y,hy,hd⟩ := within h
    have := abs_le.mp (one_step hd k)
    have := abs_le.mp (mem_move_box.mp hy k)
    rw [abs_le]
    omega
  refine ⟨k,?_⟩
  by_cases h : 0 ≤ o k
  · rw [abs_of_nonneg h] at ho
    left
    intro x hx
    have := abs_le.mp (ht hx)
    omega
  rw [abs_of_neg (lt_of_not_ge h)] at ho
  right
  intro x hx
  have := abs_le.mp (ht hx)
  omega

theorem far_tube (hv : v+1 ≤ n) (k : Fin 3) {a : ℤ} (ha : 3*(n:ℤ) ≤ |a|)
    (hs : ∀ x ∈ S, x k = a) : Far n (thick S v) := by
  have ht {x} (h : x ∈ collar (thick S v)) : |x k - a| ≤ v+1 := by
    obtain ⟨y,hy,hd⟩ := within h
    obtain ⟨z,hz,hzy⟩ := mem_thick.mp hy
    have := abs_le.mp (one_step hd k)
    have := abs_le.mp (dist_le_iff.mp hzy k)
    have := hs z hz
    rw [abs_le]
    omega
  refine ⟨k,?_⟩
  by_cases h : 0 ≤ a
  · rw [abs_of_nonneg h] at ha
    left
    intro x hx
    have := abs_le.mp (ht hx)
    omega
  rw [abs_of_neg (lt_of_not_ge h)] at ha
  right
  intro x hx
  have := abs_le.mp (ht hx)
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell
end
