module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-!
# The six short square arms

Longitudinal distances are counted from the face of the central cube.
The transverse box has the full face width, including both endpoints.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

namespace Cross

open Slide (Arm coord)

variable {u w a b d e s : ℕ} {x y : Site} {i j : Arm}

/-- Sites at longitudinal distances a through b beyond a face. -/
def slab (u a b : ℕ) (i : Arm) : Finset Site :=
  (box (u + b)).filter fun x =>
    ((u + a : ℕ) : ℤ) ≤ coord i x ∧ ∀ k ≠ i.1, |x k| ≤ (u : ℤ)

theorem coord_bounds (i : Arm) (hx : x ∈ box u) :
    -(u : ℤ) ≤ coord i x ∧ coord i x ≤ (u : ℤ) := by
  have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i.1)
  unfold coord
  split <;> omega

theorem mem_slab :
    x ∈ slab u a b i ↔ ((u + a : ℕ) : ℤ) ≤ coord i x ∧
      coord i x ≤ ((u + b : ℕ) : ℤ) ∧ ∀ k ≠ i.1, |x k| ≤ (u : ℤ) := by
  rw [slab, Finset.mem_filter]
  refine ⟨fun h => ⟨h.2.1, (coord_bounds i h.1).2, h.2.2⟩, fun h => ?_⟩
  refine ⟨Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr ?_, h.1, h.2.2⟩
  by_cases hk : k = i.1
  · subst k
    unfold coord at h
    split at h <;> omega
  · have h' := abs_le.mp (h.2.2 k hk)
    omega

theorem slab_mono (ha : d ≤ a) (hb : b ≤ e) : slab u a b i ⊆ slab u d e i := by
  intro x hx
  rw [mem_slab] at hx ⊢
  exact ⟨by omega, by omega, hx.2.2⟩

theorem slab_box : slab u a b i ⊆ box (u + b) := Finset.filter_subset _ _

theorem slab_separated (h : b < d) : Disjoint (slab u a b i) (slab u d e i) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  rw [mem_slab] at hx hy
  omega

theorem slab_outside (ha : 0 < a) : Disjoint (slab u a b i) (box u) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have hl := (mem_slab.mp hx).1
  have hu := (coord_bounds i hy).2
  omega

theorem unique_face (hx : x ∈ slab u a b i) (hy : (u : ℤ) < coord j x) : i = j := by
  obtain ⟨hl, _, ht⟩ := mem_slab.mp hx
  have he : j.1 = i.1 := by
    by_contra hn
    have h := abs_le.mp (ht j.1 hn)
    unfold coord at hy
    split at hy <;> omega
  have hsign : i.2 = j.2 := by
    unfold coord at hl hy
    rw [he] at hy
    split at hl <;> split at hy <;> simp_all <;> omega
  exact Prod.ext he.symm hsign

theorem arms_disjoint (ha : 0 < d) (hne : i ≠ j) :
    Disjoint (slab u a b i) (slab u d e j) := by
  refine Finset.disjoint_left.mpr fun x hx hy => hne (unique_face hx ?_)
  have hl := (mem_slab.mp hy).1
  omega

/-- The complete cross with arm length 8w. -/
def volume (u w : ℕ) := box u ∪ unionOf (slab u 1 (8 * w))

theorem slab_volume (ha : 1 ≤ a) (hb : b ≤ 8 * w) :
    slab u a b i ⊆ volume u w :=
  fun _ hx => Finset.mem_union_right _ (mem_unionOf.mpr ⟨i, slab_mono ha hb hx⟩)

theorem volume_face (hx : x ∈ volume u w) (hh : (u : ℤ) < coord i x) :
    x ∈ slab u 1 (8 * w) i := by
  rcases Finset.mem_union.mp hx with h | h
  · exact (not_lt_of_ge (coord_bounds i h).2 hh).elim
  obtain ⟨j, hj⟩ := mem_unionOf.mp h
  exact unique_face hj hh ▸ hj

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
