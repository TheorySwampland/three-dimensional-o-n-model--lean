module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Graph
public import MaximalCorrelation.Axis
import Mathlib.Tactic.Abel

/-!
# Reflected halves of a finite lattice

Reflect a set of sites at heights at most h in the bond plane h+1/2.
All crossing edges are vertical and have their lower end on the
uppermost layer of the original half.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter MeasureTheory NonGaussian WallGate
open XY.Current (internalBonds mem_internal internal_mono)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology


structure Half where
  h : ℕ
  left : Finset Site
  below : ∀ x ∈ left, x 2 ≤ (h : ℤ)

namespace Half

variable (D : Half)

def flip := axisReflection 2 (2*(D.h : ℤ)+1)

theorem flip_apply (x : Site) (i : Fin 3) :
    D.flip x i = if i = 2 then 2*(D.h : ℤ)+1 - x 2 else x i := by
  rw [flip, axisReflection, Function.update_apply]

@[simp] theorem flip_z (x : Site) : D.flip x 2 = 2*(D.h : ℤ)+1 - x 2 := by
  rw [D.flip_apply, ite_eq_left rfl]

@[simp] theorem flip_flip (x : Site) : D.flip (D.flip x) = x := by
  funext i
  by_cases h : i = 2
  · subst i
    rw [D.flip_z, D.flip_z]
    omega
  · rw [D.flip_apply, ite_eq_right h, D.flip_apply, ite_eq_right h]

theorem flip_injective : Function.Injective D.flip :=
  Function.Involutive.injective D.flip_flip

def right := D.left.image D.flip
def full := D.left ∪ D.right
def face := D.left.filter (fun x => x 2 = (D.h : ℤ))

theorem mem_right {x : Site} : x ∈ D.right ↔ D.flip x ∈ D.left := by
  rw [right, Finset.mem_image]
  exact ⟨fun ⟨y, hy, he⟩ => by rw [← he, flip_flip]; exact hy,
    fun h => ⟨_, h, D.flip_flip x⟩⟩

theorem above {x : Site} (hx : x ∈ D.right) : (D.h : ℤ) < x 2 := by
  have h := D.below _ (D.mem_right.mp hx)
  rw [D.flip_z] at h
  omega

theorem disjoint : Disjoint D.left D.right :=
  Finset.disjoint_left.mpr fun x h g => (D.above g).not_ge (D.below x h)

theorem left_full : D.left ⊆ D.full := Finset.subset_union_left

theorem flip_full {x : Site} (hx : x ∈ D.left) : D.flip x ∈ D.full :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

def reverse (e : LatticeBond) : LatticeBond :=
  (if e.2 = 2 then D.flip (target e) else D.flip e.1, e.2)

theorem reverse_target (e : LatticeBond) :
    target (D.reverse e) = if e.2 = 2 then D.flip e.1 else D.flip (target e) := by
  funext i
  by_cases hj : e.2 = 2 <;> by_cases hi : i = 2 <;>
    simp [target, reverse, flip_apply, Pi.single_apply, hj, hi]; omega

@[simp] theorem reverse_reverse (e : LatticeBond) : D.reverse (D.reverse e) = e := by
  have he : (D.reverse e).2 = e.2 := rfl
  apply Prod.ext
  · change (if (D.reverse e).2 = 2 then D.flip (target (D.reverse e))
      else D.flip (D.reverse e).1) = _
    rw [he, D.reverse_target]
    by_cases h : e.2 = 2 <;> simp [h, reverse]
  · rfl

theorem reverse_mem {e : LatticeBond} :
    D.reverse e ∈ internalBonds D.left ↔ e ∈ internalBonds D.right := by
  rw [mem_internal, mem_internal, D.mem_right, D.mem_right, D.reverse_target]
  by_cases h : e.2 = 2 <;> simp [reverse, h, and_comm]

theorem flip_face {x : Site} (hx : x ∈ D.face) : target (x,2) = D.flip x := by
  have hh := (Finset.mem_filter.mp hx).2
  funext i
  by_cases hi : i = 2 <;> simp [target, flip_apply, hi]; omega

def crossing := D.face.image (fun x => (x, (2 : Fin 3)))

theorem crossing_mem {e : LatticeBond} :
    e ∈ D.crossing ↔ e.1 ∈ D.left ∧ target e ∈ D.right := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    rw [D.flip_face hx, D.mem_right, D.flip_flip]
    exact ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).1⟩
  · rintro ⟨h, h'⟩
    have hf := D.below _ h
    have hg := D.above h'
    change (D.h : ℤ) < e.1 2 + (Pi.single e.2 (1 : ℤ) : Site) 2 at hg
    rw [Pi.single_apply] at hg
    obtain ⟨hd, he⟩ : e.2 = 2 ∧ e.1 2 = (D.h : ℤ) := by split at hg <;> omega
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨h, he⟩, Prod.ext rfl hd.symm⟩

theorem internal_split : internalBonds D.full =
    internalBonds D.left ∪ internalBonds D.right ∪ D.crossing := by
  ext e
  rw [Finset.mem_union, Finset.mem_union, D.crossing_mem, mem_internal, mem_internal, mem_internal,
    full, Finset.mem_union, Finset.mem_union]
  have he : e.1 ∈ D.right → target e ∈ D.left → False := by
    intro h g
    have hf := D.below _ g
    have hg := D.above h
    change e.1 2 + (Pi.single e.2 (1 : ℤ) : Site) 2 ≤ (D.h : ℤ) at hf
    rw [Pi.single_apply] at hf
    split at hf <;> omega
  tauto

theorem disjoint_internal : Disjoint (internalBonds D.left) (internalBonds D.right) :=
  Finset.disjoint_left.mpr fun _ h g =>
    Finset.disjoint_left.mp D.disjoint (mem_internal.mp h).1 (mem_internal.mp g).1

theorem disjoint_crossing :
    Disjoint (internalBonds D.left ∪ internalBonds D.right) D.crossing := by
  apply Finset.disjoint_left.mpr
  intro e he hg
  obtain ⟨h, g⟩ := D.crossing_mem.mp hg
  rcases Finset.mem_union.mp he with H | H
  · exact Finset.disjoint_left.mp D.disjoint (mem_internal.mp H).2 g
  · exact Finset.disjoint_left.mp D.disjoint h (mem_internal.mp H).1

end Half

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even
end
