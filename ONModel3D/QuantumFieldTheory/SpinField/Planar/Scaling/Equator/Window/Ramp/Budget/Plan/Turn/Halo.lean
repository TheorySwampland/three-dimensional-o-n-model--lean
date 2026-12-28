module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Local

/-! One-site boundaries on the two sides of a trial. The enlarged
inner box leaves a neighborhood of the old wall where spins are
unobserved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics Scale Budget.Geometry
open NonGaussian.Encounter (cube mem_cube)
open Stress.Fixed.Construction.Mesh.Root.Block (neighbor_dist)

variable {A B : Finset Site} {x y z : Site} {r s t : ℕ}

def halo (A : Finset Site) (r : ℕ) :=
  A.biUnion fun x => move x (box r)

theorem mem_halo : x ∈ halo A r ↔ ∃ y ∈ A, dist x y ≤ r := by
  simp only [halo,mem_biUnion,Bridge.in_cube]

theorem self_halo (A : Finset Site) (r : ℕ) : A ⊆ halo A r :=
  fun x hx => mem_halo.mpr ⟨x,hx,by simp⟩

theorem halo_mono (hab : A ⊆ B) (hrs : r ≤ s) : halo A r ⊆ halo B s := by
  intro x hx
  obtain ⟨y,hy,hd⟩ := mem_halo.mp hx
  exact mem_halo.mpr ⟨y,hab hy,hd.trans (Nat.cast_le.mpr hrs)⟩

theorem halo_step (hx : x ∈ halo A r) (hy : dist y x ≤ s) (hl : r+s ≤ t) :
    y ∈ halo A t := by
  obtain ⟨z,hz,h⟩ := mem_halo.mp hx
  exact mem_halo.mpr ⟨z,hz,(dist_triangle y x z).trans
    ((add_le_add hy h).trans (by exact_mod_cast (show s+r ≤ t by omega)))⟩

theorem halo_cube (ha : A ⊆ move x (box r)) (hl : r+s ≤ t) :
    halo A s ⊆ move x (box t) := by
  intro y hy
  obtain ⟨z,hz,h⟩ := mem_halo.mp hy
  exact Bridge.in_cube.mpr ((dist_triangle y z x).trans
    ((add_le_add h (Bridge.in_cube.mp (ha hz))).trans
      (by exact_mod_cast (show s+r ≤ t by omega))))

theorem halo_boundary (A : Finset Site) (r : ℕ) :
    neighborhood (halo A r) ⊆ (halo A (r+1) \ halo A r) ∪ halo A r := by
  intro x hx
  by_cases h : x ∈ halo A r
  · exact mem_union_right _ h
  obtain ⟨y,hy,hd⟩ := neighbor_dist hx h
  exact mem_union_left _ (mem_sdiff.mpr ⟨halo_step hy
    (s := 1) (by rwa [Nat.cast_one,dist_eq_norm]) le_rfl,h⟩)

theorem inset_boundary (t : ℕ) (z : Site) :
    neighborhood (inner t 1 z) ⊆ border t 1 z ∪ inner t 1 z := by
  intro x hx
  by_cases h : x ∈ inner t 1 z
  · exact mem_union_right _ h
  obtain ⟨y,hy,hd⟩ := neighbor_dist hx h
  refine mem_union_left _ (mem_sdiff.mpr ⟨mem_cube.mpr fun i => ?_,h⟩)
  have hxy := (dist_pi_le_iff zero_le_one).mp ((dist_eq_norm x y).trans_le hd) i
  rw [Int.dist_eq] at hxy
  have he := abs_le.mp (show |x i-y i| ≤ (1:ℤ) by exact_mod_cast hxy)
  have := mem_cube.mp hy i
  omega


theorem inset_of_room (h : move x (box 1) ⊆ cube (corner t z) t) :
    x ∈ inner t 1 z := by
  have ha : (fun i => x i - 1) ∈ move x (box 1) := by
    apply Bridge.in_cube.mpr
    rw [Nat.cast_one,dist_pi_le_iff zero_le_one]
    intro i
    simp
  have hb : (fun i => x i + 1) ∈ move x (box 1) := by
    apply Bridge.in_cube.mpr
    rw [Nat.cast_one,dist_pi_le_iff zero_le_one]
    intro i
    simp
  refine mem_cube.mpr fun i => ?_
  have h₁ := mem_cube.mp (h ha) i
  have h₂ := mem_cube.mp (h hb) i
  omega

theorem inset_cube (h : move x (box r) ⊆ cube (corner t z) t) (hs : s < r) :
    move x (box s) ⊆ inner t 1 z := by
  intro y hy
  refine inset_of_room ?_
  intro u hu
  exact h (Bridge.in_cube.mpr ((dist_triangle u y x).trans
    ((add_le_add (Bridge.in_cube.mp hu) (Bridge.in_cube.mp hy)).trans
      (by exact_mod_cast (show 1+s ≤ r by omega)))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
