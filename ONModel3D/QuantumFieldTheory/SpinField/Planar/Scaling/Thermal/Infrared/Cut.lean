module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Two retained components at the actual heated temperature. Apply
the finite-graph pinning estimate before taking the free-state limit.
No stress tensor, full scaling limit or conformal law is used. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.ContactGrid (aligned_exterior)
open Stress.Fixed.Construction.WallGate
  (Family Cost cube_disjoint cube_inside origin_mem outside_inside)
open scoped Topology

/-- Pinning the observed region and the cut surface, first at equal
angles and then at a quarter turn, costs at most `C` on each side. -/
def Pinning (β : ℝ) (n : ℕ) (C : ℝ) : Prop :=
  Cost β (box (4*n)) (box n) (cubeWall (4*n)) C ∧
    ∀ m, 8*n ≤ m → Cost β (box m \ box (4*n)) (box m \ box (8*n)) (cubeWall (4*n+1)) C

variable {β C : ℝ} {n k : ℕ}

theorem Pinning.product (h : Pinning β n C) (hβ : 0 ≤ β) (hC : 0 < C)
    (hn : 0 < n) (hk : 8*n ≤ k) {X Y : Observable}
    (hx : DependsOn X (box n : Set Site))
    (hy : DependsOn Y (box k \ box (8*n) : Finset Site)) :
    (∫ σ, |X σ| * |Y σ| ∂(XY.freeLaw β (box k)).toMeasure) ≤
      C * C * ((∫ σ, |X σ| ∂(XY.freeLaw β (box (4*n))).toMeasure) *
        ∫ σ, |Y σ| ∂(XY.freeLaw β (box k \ box (4*n))).toMeasure) := by
  let D (b : Bool) := if b then box (4*n) else box k \ box (4*n)
  let S (b : Bool) := if b then box n else box k \ box (8*n)
  let T (b : Bool) := if b then cubeWall (4*n) else cubeWall (4*n+1)
  have hf : Family (box k) D S T := by
    have hd : Disjoint (box (4*n)) (box k \ box (4*n)) :=
      Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
    constructor
    · rintro (_|_)
      · exact Finset.sdiff_subset
      · exact Critical.Cut.box_subset (by omega)
    · intro i j h
      cases i <;> cases j
      · exact (h rfl).elim
      · exact hd.symm
      · exact hd
      · exact (h rfl).elim
    · rintro (_|_)
      · exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Critical.Cut.box_subset (by omega))
      · exact Critical.Cut.box_subset (by omega)
    · rintro (_|_)
      · change cubeWall (4*n+1) ⊆ box k \ box (4*n)
        rw [cubeWall, Nat.add_sub_cancel]
        exact Finset.sdiff_subset_sdiff (Critical.Cut.box_subset (by omega)) (Finset.Subset.refl _)
      · exact Finset.sdiff_subset
    · rintro (_|_)
      · exact Finset.disjoint_left.mpr fun _ hi hj =>
          (Finset.mem_sdiff.mp hi).2 (Critical.Cut.box_subset (by omega) (Finset.mem_sdiff.mp hj).1)
      · exact cube_disjoint hn
    · rintro (_|_)
      · exact outside_inside _ _
      · exact Finset.inter_subset_left.trans (cube_inside (by omega))
  let F (b : Bool) := if b then X else Y
  have ht (b : Bool) : Cost β (D b) (S b) (T b) C := by
    cases b
    · exact h.2 _ hk
    · exact h.1
  have hs (b : Bool) : DependsOn (fun σ => |F b σ|) (S b : Set Site) := by
    cases b
    · exact fun _ _ he => congrArg abs (hy he)
    · exact fun _ _ he => congrArg abs (hx he)
  have hu := hf.estimate hβ ⟨0, origin_mem _⟩ (C := fun _ => C) (fun _ => hC) ht
    (F := fun b σ => |F b σ|) (fun b => (F b).continuous.abs) (fun _ _ => abs_nonneg _) hs
  simp only [Fintype.prod_bool] at hu
  simp only [XY.freeLaw, aligned_exterior]
  exact hu

theorem Pinning.cubes (h : Pinning β n C) (hβ : 0 ≤ β) (hC : 0 < C)
    (hn : 0 < n) (hk : n ≤ k) {X : Observable} (hx : DependsOn X (box n : Set Site)) :
    (∫ σ, |X σ| ∂(XY.freeLaw β (box (4*k))).toMeasure) ≤
      C * ∫ σ, |X σ| ∂(XY.freeLaw β (box (4*n))).toMeasure := by
  have hf : Family (box (4*k)) (fun _ : Unit => box (4*n)) (fun _ => box n)
      (fun _ => cubeWall (4*n)) :=
    ⟨fun _ => Critical.Cut.box_subset (by omega), fun _ _ he => (he (Subsingleton.elim _ _)).elim,
      fun _ => Critical.Cut.box_subset (by omega), fun _ => Finset.sdiff_subset,
      fun _ => cube_disjoint hn, fun _ => Finset.inter_subset_left.trans (cube_inside (by omega))⟩
  have hu := hf.estimate hβ ⟨0, origin_mem _⟩ (C := fun _ => C) (fun _ => hC) (fun _ => h.1)
    (F := fun _ σ => |X σ|) (fun _ => X.continuous.abs) (fun _ _ => abs_nonneg _)
    (fun _ _ _ he => congrArg abs (hx he))
  simpa only [Fintype.prod_unique, XY.freeLaw, aligned_exterior] using hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
