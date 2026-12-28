module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Weight
public import Mathlib.Order.Partition.Finpartition

/-! A rooted forest determines its connected components. The
combinatorial sum over crossing choices can therefore be injected into
the sum over root sets and parent maps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant

open Finset Forest

abbrev Shape (I : Type) [Fintype I] [DecidableEq I] := Σ s : Finset I, ↥(sᶜ) → I
abbrev Partition (I : Type) [Fintype I] [DecidableEq I] := Finpartition (univ : Finset I)

variable {I : Type} [Fintype I] [DecidableEq I] {π ρ : Partition I}
  {w : Shape I} {i j : I}

/-- A part is stable under the parent map and contains at most one root.
The existence of a root follows from the ordering. -/
def Realizes (w : Shape I) (π : Partition I) : Prop :=
  (∀ j, π.part (w.2 j) = π.part j.val) ∧
    ∀ A ∈ π.parts, ∀ i ∈ w.1, i ∈ A → ∀ j ∈ w.1, j ∈ A → i = j

private theorem common_root (ho : Ordered w.1 w.2) (hπ : Realizes w π)
    (hρ : Realizes w ρ) (i : I) :
    ∃ j ∈ w.1, j ∈ π.part i ∧ j ∈ ρ.part i := by
  obtain ⟨rank,_,h⟩ := ho
  induction i using WellFounded.induction (measure rank).wf with
  | h i ih =>
    by_cases hi : i ∈ w.1
    · exact ⟨i,hi,π.mem_part (mem_univ _),ρ.mem_part (mem_univ _)⟩
    let u : ↥(w.1ᶜ) := ⟨i,mem_compl.mpr hi⟩
    obtain ⟨j,hj,h₁,h₂⟩ := ih _ (h u)
    rw [hπ.1 u] at h₁
    rw [hρ.1 u] at h₂
    exact ⟨j,hj,h₁,h₂⟩

private theorem refine_part (ho : Ordered w.1 w.2) (hπ : Realizes w π)
    (hρ : Realizes w ρ) (i : I) : π.part i ⊆ ρ.part i := by
  intro j hj
  obtain ⟨a,ha,haπ,haρ⟩ := common_root ho hπ hρ i
  obtain ⟨b,hb,hbπ,hbρ⟩ := common_root ho hπ hρ j
  have hi : π.part i ∈ π.parts := π.part_mem.mpr (mem_univ i)
  rw [π.part_eq_of_mem hi hj] at hbπ
  have he := hπ.2 _ hi a ha haπ b hb hbπ
  subst b
  have he' := ρ.eq_of_mem_parts (ρ.part_mem.mpr (mem_univ i))
    (ρ.part_mem.mpr (mem_univ j)) haρ hbρ
  rw [he']
  exact ρ.mem_part (mem_univ j)

theorem Realizes.unique (hπ : Realizes w π) (hρ : Realizes w ρ)
    (ho : Ordered w.1 w.2) : π = ρ := by
  have he (i : I) := Subset.antisymm (refine_part ho hπ hρ i) (refine_part ho hρ hπ i)
  refine Finpartition.ext (Subset.antisymm ?_ ?_)
  · intro A hA
    obtain ⟨i,hi⟩ := π.nonempty_of_mem_parts hA
    rw [← π.part_eq_of_mem hA hi,he]
    exact ρ.part_mem.mpr (mem_univ i)
  · intro A hA
    obtain ⟨i,hi⟩ := ρ.nonempty_of_mem_parts hA
    rw [← ρ.part_eq_of_mem hA hi,← he]
    exact π.part_mem.mpr (mem_univ i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant
end
