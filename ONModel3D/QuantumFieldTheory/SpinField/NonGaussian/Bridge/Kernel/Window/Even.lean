module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Count

/-! Even charge of the exposed bonds in `ising-i/trace.md`, vacuum loop
deletion. Fix a balancing alpha orientation of the deleted list. Each
delta orientation differs from it by reversing a subset of labelled
copies, so the delta character is the square of an integer character. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window

open StatisticalMechanics.PhaseDiagram XY Bridge.Orientation

variable {I : Type}

/-- One charge for each reversed copy, with its new direction. -/
def reversedCharge (d : List (I × I)) (u t : Fin d.length → Bool) : Charge I :=
  ∏ i, if t i = u i then 1 else Current.direction
    (fun e : I × I => evaluation e.1 / evaluation e.2) (d.get i,t i)

theorem reversedCharge_sq (d : List (I × I)) (u t : Fin d.length → Bool) :
    reversedCharge d u t ^ 2 = internal d t / internal d u := by
  rw [reversedCharge,← Finset.prod_pow,internal,internal,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases ht : t i <;> cases hu : u i <;>
    simp [Current.direction,sq,div_eq_mul_inv]

variable [Fintype I]

theorem balancing_orientation (d : List (I × I)) (hd : orient d 1 ≠ 0) :
    ∃ u, internal d u = 1 := by
  classical
  have hc : (count d 1 : ℝ) ≠ 0 := by
    rw [count_eq]
    exact mul_ne_zero (by positivity) hd
  have hp : 0 < count d 1 := Nat.pos_of_ne_zero (fun h => hc (by rw [h,Nat.cast_zero]))
  unfold count at hp
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hp
  exact ⟨u,by simpa only [one_mul] using (Finset.mem_filter.mp hu).2⟩

theorem orient_append (d r : List (I × I)) (p : Charge I) :
    (2 ^ d.length : ℝ) * orient (d ++ r) p =
      ∑ t : Fin d.length → Bool, orient r (p * internal d t) := by
  induction d generalizing p with
  | nil => simp [internal]
  | cons e d ih =>
    obtain ⟨u,v⟩ := e
    let E := Fin.consEquiv (fun _ : Fin (d.length + 1) => Bool)
    erw [← Equiv.sum_comp E,Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [E,Fin.consEquiv_apply,internal_cons,Bool.false_eq_true,ite_false,ite_true,
      ← mul_assoc,← ih,List.cons_append,List.length_cons]
    rw [pow_succ,mul_assoc,orient_cons,mul_add]

/-- Sum over all independent orientations of the exposed copies,
including when the residual list or the exposed list is empty. -/
theorem even_shift (d : List (I × I)) (hd : orient d 1 ≠ 0) :
    ∃ Q : (Fin d.length → Bool) → Charge I, ∀ (r : List (I × I)) (p : Charge I),
      orient (d ++ r) p = (2 ^ d.length : ℝ)⁻¹ *
        ∑ t : Fin d.length → Bool, orient r (p * Q t ^ 2) := by
  obtain ⟨u,hu⟩ := balancing_orientation d hd
  refine ⟨reversedCharge d u,fun r p => ?_⟩
  simp only [reversedCharge_sq,hu,div_one,← orient_append]
  exact (inv_mul_cancel_left₀ (by positivity) _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window
end
