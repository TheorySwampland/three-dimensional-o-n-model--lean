module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Box.Geometry
import Mathlib.Tactic

/-! A finite square of a lattice plane and the six outer faces of a cube around
its center separate the two sides of the plane near the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open CenterPlane
open Directional (adjacent mem_adjacent)
open PhaseDiagram.Pressure (box_mem_iff)
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction (Side face face_mem boundary)

variable {i : Fin 3} {o : Site} {D r : ℕ} {A B : Finset Site}

/-- The square of radius `D` around `o` in the plane through `o`. -/
def patch (i : Fin 3) (o : Site) (D : ℕ) : Finset Site :=
  ((box D).image (o + ·)).filter fun x => x i = o i

theorem mem_patch {x : Site} : x ∈ patch i o D ↔ x - o ∈ box D ∧ x i = o i := by
  simp only [patch,Finset.mem_filter,Finset.mem_image]
  refine and_congr_left' ⟨?_,fun h => ⟨x-o,h,add_sub_cancel _ _⟩⟩
  rintro ⟨z,hz,rfl⟩
  simpa using hz

theorem patch_subset (i : Fin 3) (o : Site) (D : ℕ) :
    (patch i o D : Set Site) ⊆ level i (o i) := fun _ hx => (mem_patch.mp hx).2

theorem face_subset (o : Site) (D : ℕ) (e : Side) : (face o D e : Set Site) ⊆
    level e.1 (QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.level o D e) :=
  fun _ hx => (face_mem.mp hx).2

/-- Neighbors differ by at most one in every coordinate. -/
theorem adjacent_near {x y : Site} (h : y ∈ adjacent x) (j : Fin 3) :
    y j ≤ x j + 1 ∧ x j ≤ y j + 1 := by
  obtain ⟨l,rfl | rfl⟩ := mem_adjacent.mp h <;>
    simp only [Pi.add_apply,Pi.sub_apply,Pi.single_apply] <;> split <;> omega

theorem box_of_adjacent {x y : Site} (hx : x - o ∈ box r) (h : y ∈ adjacent x) :
    y - o ∈ box (r+1) := by
  rw [box_mem_iff] at hx ⊢
  intro j
  have h₁ := hx j
  have h₂ := adjacent_near h j
  rw [Pi.sub_apply] at h₁ ⊢
  push_cast
  omega

theorem mem_rim_near {S A' : Finset Site} (hA' : ∀ x ∈ A', x - o ∈ box r) {x : Site}
    (hx : x ∈ rim S A B A') : x - o ∈ box (r+1) ∧ x ∉ S ∧ ∃ z ∈ A', x ∈ adjacent z := by
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨z,hz,hxz⟩ := Finset.mem_biUnion.mp hx
  exact ⟨box_of_adjacent (hA' z hz) hxz,fun hs => hn (by simp [hs]),z,hz,hxz⟩

/-- The square and the faces close the plane between two sets near its center. -/
theorem closed_patch (hr : r + 1 ≤ D) (hA : ∀ x ∈ A, x - o ∈ box r ∧ x i + 1 ≤ o i)
    (hB : ∀ x ∈ B, x - o ∈ box r ∧ o i + 1 ≤ x i) :
    Closed (patch i o D) A B (face o D) {x | x - o ∈ box D ∧ x i ≤ o i} where
  left := Finset.disjoint_left.mpr fun x hx hs => by
    have h₁ := (hA x hx).2
    have h₂ := (mem_patch.mp hs).2
    omega
  right := Finset.disjoint_left.mpr fun x hx hs => by
    have h₁ := (hB x hx).2
    have h₂ := (mem_patch.mp hs).2
    omega
  separate := Finset.disjoint_left.mpr fun x hx hs => by
    have h₁ := (hB x hx).2
    have h₂ := (hA x hs).2
    omega
  bond x hx z hz h := by
    have h₁ := (hA x hx).2
    have h₂ := (hB z hz).2
    have h₃ := adjacent_near h i
    omega
  near x hx := by
    obtain ⟨hb,-,z,hz,h⟩ := mem_rim_near (fun x hx => (hA x hx).1) hx
    refine ⟨monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ hr hb,?_⟩
    have h₁ := (hA z hz).2
    have h₂ := adjacent_near h i
    omega
  far x hx := by
    obtain ⟨-,hs,z,hz,h⟩ := mem_rim_near (fun x hx => (hB x hx).1) hx
    refine fun hW => hs (mem_patch.mpr ⟨hW.1,?_⟩)
    have h₁ := (hB z hz).2
    have h₂ := adjacent_near h i
    have h₃ := hW.2
    omega
  close x hx y hy h := by
    by_cases hb : y - o ∈ box D
    · refine .inl (.inl (mem_patch.mpr ⟨hx.1,?_⟩))
      have h₁ : ¬ y i ≤ o i := fun h' => hy ⟨hb,h'⟩
      have h₂ := adjacent_near h i
      have h₃ := hx.2
      omega
    · obtain ⟨e,he⟩ := boundary hx.1 hb (by
        obtain ⟨j,rfl | rfl⟩ := mem_adjacent.mp h
        · exact ⟨j,.inl rfl⟩
        · exact ⟨j,.inr (sub_add_cancel _ _).symm⟩)
      exact .inr (.inr ⟨e,he⟩)

/-- The faces are far from every neighbor of the two sets. -/
theorem face_distance {x : Site} (hx : x - o ∈ box (r+1)) (hr : 3 * r ≤ D) (e : Side) :
    (D : ℝ) / 2 ≤ |((x e.1 -
      QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.level o D e : ℤ) : ℝ)| := by
  have h₁ := (box_mem_iff _ _).mp hx e.1
  rw [Pi.sub_apply] at h₁
  push_cast at h₁
  have h₂ : (D : ℤ) ≤ 2 * |x e.1 -
      QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.level o D e| := by
    unfold QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.level
    split
    · rw [abs_of_nonpos (by omega)]
      omega
    · rw [abs_of_nonneg (by omega)]
      omega
  have h₃ : (D : ℝ) ≤ 2 * |((x e.1 -
      QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.level o D e : ℤ) : ℝ)| := by
    exact_mod_cast h₂
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
