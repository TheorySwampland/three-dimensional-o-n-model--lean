module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Step

/-! Colour comparison for a finite list of interaction slots. The
sites and edge occurrences may repeat. Unused colours are summed
on both sides so that every recursion has the same index type. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology ComplexConjugate

open Finset

variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
  {r : I → Option (Fin 2)} {p q : I → V} {s : Finset I} {i j : I}

/-- Any admissible transfer consumes the unique possible colour of
its interaction slot. The factor of a half cancels between the two
bases, independently of the orientation of the edge. -/
theorem move_total (m : Bool) (hr : r i ≠ none) (p q : I → V) (s : Finset I) (j : I) :
    (∑ f, move m r p q s i j f) =
      if r j = none then
        (if p j = p i then total m r (Function.update p i (q j)) q (s.erase j) / 2 else 0) +
        (if q j = p i then total m r (Function.update p i (p j)) q (s.erase j) / 2 else 0)
      else 0 := by
  obtain ⟨c, hc⟩ : ∃ c, r i = some c := by cases h : r i <;> simp_all
  have hd (f : I → Fin 2) : paint m r f i = if m then 0 else c := by simp [paint, hc]
  by_cases hj : r j = none
  · simp only [move, hj, ite_true, hd, sum_add_distrib, sum_term]
  simp [move, hj]

private theorem step_le (hr : r i ≠ none) (p q : I → V)
    (h : ∀ j ∈ s, ∀ p' : I → V,
      total false r p' q (s.erase j) ≤ total true r p' q (s.erase j))
    (hi : i ∈ s) :
    ∑ f, step false r p q s i f ≤ ∑ f, step true r p q s i f := by
  simp only [step, sum_add_distrib]
  apply add_le_add
  · by_cases he : q i = p i
    · simpa only [he, ite_true, total] using h i hi p
    simp [he]
  rw [sum_comm, sum_comm (s := Finset.univ)]
  refine sum_le_sum fun j hj => ?_
  rw [move_total false hr, move_total true hr]
  split
  · have h' := h j (mem_of_mem_erase hj)
    apply add_le_add <;> split
    · exact div_le_div_of_nonneg_right (h' _) two_pos.le
    · exact le_rfl
    · exact div_le_div_of_nonneg_right (h' _) two_pos.le
    · exact le_rfl
  exact le_rfl

theorem compare (r : I → Option (Fin 2)) (p q : I → V) (s : Finset I) :
    total false r p q s ≤ total true r p q s := by
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    by_cases hz : ∀ i ∈ s, r i = none
    · exact free r p q s hz
    push Not at hz
    obtain ⟨i,hi,hr⟩ := hz
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + (degree p q s i : ℝ))
    unfold total
    rw [mul_sum, mul_sum]
    exact (sum_le_sum fun f _ => step_real p q hi hr f).trans
      ((step_le hr p q (fun j hj => ih _ (erase_ssubset hj)) hi).trans
        (sum_le_sum fun f _ => step_character r p q hi f))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
