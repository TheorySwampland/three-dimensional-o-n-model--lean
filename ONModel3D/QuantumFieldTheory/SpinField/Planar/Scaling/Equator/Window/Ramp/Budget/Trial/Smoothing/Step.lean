module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Definition

/-! A shift in a lattice cube splits into coordinate steps without
leaving that cube. A negative coordinate uses the positive difference
at the other endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing

open Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

def steps (u : Site) := ∑ i, (u i).natAbs

variable {u z : Site} {r s : ℕ}

theorem steps_bound (hu : u ∈ box s) : steps u ≤ 3*s := by
  have h (i : Fin 3) (_ : i ∈ (univ : Finset (Fin 3))) : (u i).natAbs ≤ s := by
    have := (box_mem_iff ..).mp hu i
    omega
  simpa [steps]
    using (sum_le_sum h)

theorem shift_mem (hz : z ∈ box r) (hu : u ∈ box s) : z+u ∈ box (r+s) := by
  refine (box_mem_iff ..).mpr fun i => ?_
  have h₁ := (box_mem_iff ..).mp hz i
  have h₂ := (box_mem_iff ..).mp hu i
  rw [Pi.add_apply]
  omega

theorem retreat (hu : u ∈ box s) (h : u ≠ 0) :
    ∃ v ∈ box s, steps v + 1 = steps u ∧
      ∃ i : Fin 3, u = v + axis i ∨ v = u + axis i := by
  have h₀ : ∃ i : Fin 3, u i ≠ 0 := by
    by_contra! ht
    exact h (funext ht)
  obtain ⟨i,hi⟩ := h₀
  let v := Function.update u i (if 0 < u i then u i - 1 else u i + 1)
  have hv : v i = if 0 < u i then u i - 1 else u i + 1 := by simp [v]
  have hv' (j : Fin 3) (hne : j ≠ i) : v j = u j := Function.update_of_ne hne _ _
  refine ⟨v,(box_mem_iff ..).mpr ?_,?_,i,?_⟩
  · intro j
    by_cases he : j = i
    · subst j
      have := (box_mem_iff ..).mp hu i
      split at hv <;> omega
    rw [hv' j he]
    exact (box_mem_iff ..).mp hu j
  · have ha : (∑ j ∈ univ.erase i, (v j).natAbs) =
        ∑ j ∈ univ.erase i, (u j).natAbs :=
      sum_congr rfl fun j hj => by rw [hv' j (ne_of_mem_erase hj)]
    unfold steps
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase univ
      (fun j => (u j).natAbs) (mem_univ i),ha]
    split at hv <;> omega
  by_cases hx : 0 < u i
  · left
    ext j
    by_cases he : j = i
    · subst j
      simp [v,axis,hx]
    simp [axis,hv' _ he,he]
  right
  ext j
  by_cases he : j = i
  · subst j
    simp [v,axis,hx]
  simp [axis,hv' _ he,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing
end
