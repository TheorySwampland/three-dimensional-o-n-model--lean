module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern.Anchor

/-! Replace one active sign by the anchor sign or its opposite.
Both operations commute with the common change of sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern

variable {V : Type} [DecidableEq V] {K L : Finset V} {F : Test V} {c i : V}

def put (c i : V) (s : Bool) (u : V → Bool) : V → Bool :=
  Function.update u i (if s then u c else !(u c))

def tie (c i : V) (s : Bool) (F : Test V) : Test V :=
  fun u v => F (put c i s u) v

def mate (i : V) (u : V → Bool) : V → Bool := Function.update u i (!(u i))

theorem mate_involutive (i : V) : Function.Involutive (mate i) := by
  intro u
  ext j
  by_cases h : j = i <;> simp [mate,h]

theorem put_minus (c i : V) (s : Bool) (u : V → Bool) :
    put c i s (minus u) = minus (put c i s u) := by
  ext j
  by_cases h : j = i <;> cases s <;> simp [minus,put,h]

theorem tie_symmetric (he : Symmetric F) (c i : V) (s : Bool) :
    Symmetric (tie c i s F) := by
  intro u v
  change F (put c i s (minus u)) (minus v) = F _ _
  rw [put_minus]
  exact he _ _

theorem tie_reads (h : Reads (insert c (insert i K)) L F) (s : Bool) :
    Reads (insert c K) L (tie c i s F) := by
  intro u v u' v' hu hv
  refine h _ _ _ _ (fun j hj => ?_) hv
  by_cases he : j = i
  · simp [he,put,hu c (Finset.mem_insert_self ..)]
  simp only [put,Function.update_of_ne he]
  exact hu j (by simp at hj ⊢; tauto)


theorem tie_tie (hne : i ≠ c) (s t : Bool) (F : Test V) :
    tie c i s (tie c i t F) = tie c i t F := by
  funext u v
  simp [tie,put,hne.symm]

theorem split_put (c i : V) (u : V → Bool) (f : (V → Bool) → ℝ) :
    f u + f (mate i u) = f (put c i true u) + f (put c i false u) := by
  by_cases h : u i = u c
  · simp [put,mate,← h]
  have he : (!(u i)) = u c := by cases ha : u i <;> cases hb : u c <;> simp_all
  simp [put,mate,← he,add_comm]

variable [Fintype V]

theorem weight_tie (c i : V) (F : Test V) :
    weight (tie c i true F) + weight (tie c i false F) = 2 * weight F := by
  have hu : (∑ u, ∑ v, F (mate i u) v) = ∑ u, ∑ v, F u v :=
    Fintype.sum_bijective (mate i) (mate_involutive i).bijective _ _ (fun _ => rfl)
  change _ = 2 * ∑ u, ∑ v, F u v
  rw [two_mul]
  conv_rhs => rhs; rw [← hu]
  simp only [weight,tie,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    (split_put c i u (fun w => F w v)).symm

theorem mean_tie (c i : V) (F : Test V) :
    mean (tie c i true F) + mean (tie c i false F) = 2 * mean F := by
  apply mul_right_cancel₀ (entries_pos V).ne'
  rw [add_mul,mul_assoc,mean_entries,mean_entries,mean_entries]
  exact weight_tie c i (fun u v => |F u v|)


theorem score_tie (c i : V) (D F : Test V) :
    score (tie c i true D) (tie c i true F) +
      score (tie c i false D) (tie c i false F) = 2 * score D F :=
  weight_tie c i (fun u v => F u v * D u v)

theorem split_score (hne : i ≠ c) (D F : Test V) :
    2 * score D F = 2 * score D (tie c i false F) +
      score (tie c i true D) (tie c i true F) - score (tie c i true D) (tie c i false F) := by
  have h := score_tie c i D (tie c i false F)
  rw [tie_tie hne,tie_tie hne] at h
  linarith only [score_tie c i D F,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern
end
