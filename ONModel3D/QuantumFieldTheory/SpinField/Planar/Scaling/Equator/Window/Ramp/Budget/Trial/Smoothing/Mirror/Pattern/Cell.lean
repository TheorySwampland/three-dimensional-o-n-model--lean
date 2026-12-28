module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern.Collapse.Update

/-! Specifying one sign pattern has uniform mass two to the negative
number of labels. Symmetrizing its indicator preserves this mass,
including when no active sign is present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern

variable {V : Type}

def matchesAt (K : Finset V) (a u : V → Bool) : ℝ :=
  ∏ i ∈ K, if u i = a i then (1:ℝ) else 0

def cell (K L : Finset V) (a b : V → Bool) : Test V :=
  fun u v => matchesAt K a u * matchesAt L b v

def evenCell (K L : Finset V) (a b : V → Bool) : Test V :=
  fun u v => (cell K L a b u v + cell K L a b (minus u) (minus v))/2

variable {K L : Finset V} (a b : V → Bool)

theorem matchesAt_nonneg (K : Finset V) (u : V → Bool) : 0 ≤ matchesAt K a u :=
  Finset.prod_nonneg fun _ _ => by split <;> norm_num

theorem matchesAt_eq {u v : V → Bool} (h : ∀ i ∈ K, u i = v i) :
    matchesAt K a u = matchesAt K a v :=
  Finset.prod_congr rfl fun i hi => by rw [h i hi]

theorem evenCell_reads (K L : Finset V) : Reads K L (evenCell K L a b) := by
  intro u v u' v' hu hv
  have h₁ : ∀ i ∈ K, minus u i = minus u' i :=
    fun i hi => congrArg Bool.not (hu i hi)
  have h₂ : ∀ i ∈ L, minus v i = minus v' i :=
    fun i hi => congrArg Bool.not (hv i hi)
  simp only [evenCell,cell,matchesAt_eq a hu,matchesAt_eq b hv,matchesAt_eq a h₁,matchesAt_eq b h₂]

theorem evenCell_symmetric (K L : Finset V) : Symmetric (evenCell K L a b) := by
  intro u v
  change evenCell _ _ _ _ (minus u) (minus v) = _
  rw [evenCell,evenCell,minus_involutive u,minus_involutive v,add_comm]

variable [DecidableEq V]

theorem split_matches {i : V} (hi : i ∉ K) (u : V → Bool) :
    matchesAt (insert i K) a u + matchesAt (insert i K) a (mate i u) = matchesAt K a u := by
  have hh : matchesAt K a (mate i u) = matchesAt K a u := by
    refine matchesAt_eq _ (fun j hj => ?_)
    exact Function.update_of_ne (by rintro rfl; contradiction) _ _
  have he (w) : matchesAt (insert i K) a w =
      (if w i = a i then (1:ℝ) else 0) * matchesAt K a w := Finset.prod_insert hi
  rw [he,he,hh]
  cases hu : u i <;> cases ha : a i <;> simp [mate,hu]

variable [Fintype V]

theorem matches_sum (K : Finset V) :
    2^K.card * (∑ u, matchesAt K a u) = (Fintype.card (V → Bool) : ℝ) := by
  induction K using Finset.induction_on with
  | empty => simp [matchesAt]
  | @insert i K hi ih =>
    have he : (∑ u, matchesAt (insert i K) a (mate i u)) = ∑ u, matchesAt (insert i K) a u :=
      Fintype.sum_bijective (mate i) (mate_involutive i).bijective _ _ fun _ => rfl
    have ht : 2 * (∑ u, matchesAt (insert i K) a u) = ∑ u, matchesAt K a u := by
      rw [two_mul]
      conv_lhs => rhs; rw [← he]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => split_matches a hi u
    rw [Finset.card_insert_of_notMem hi,pow_succ,mul_assoc,ht,ih]

theorem mass_cell (K L : Finset V) :
    2^(K.card+L.card) * weight (cell K L a b) = entries V := by
  have he : weight (cell K L a b) = (∑ u, matchesAt K a u) * ∑ v, matchesAt L b v := by
    unfold weight cell
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
  rw [he,pow_add,mul_mul_mul_comm,matches_sum,matches_sum,entries,sq]

theorem mean_cell (K L : Finset V) :
    2^(K.card+L.card) * mean (evenCell K L a b) = 1 := by
  have hp (u v) : 0 ≤ cell K L a b u v :=
    mul_nonneg (matchesAt_nonneg ..) (matchesAt_nonneg ..)
  have hq (u v) : 0 ≤ evenCell K L a b u v :=
    div_nonneg (add_nonneg (hp _ _) (hp _ _)) zero_le_two
  have hu : (∑ u, ∑ v, cell K L a b (minus u) (minus v)) = weight (cell K L a b) :=
    Fintype.sum_bijective minus minus_involutive.bijective _ _ fun _ =>
      Fintype.sum_bijective minus minus_involutive.bijective _ _ fun _ => rfl
  apply mul_right_cancel₀ (entries_pos V).ne'
  rw [mul_assoc,mean_entries,one_mul]
  simp only [abs_of_nonneg (hq _ _)]
  simp only [evenCell,← Finset.sum_div,Finset.sum_add_distrib,hu]
  change 2^(K.card+L.card) * ((weight (cell K L a b) + weight (cell K L a b))/2) = _
  rw [add_self_div_two,mass_cell]

theorem cell_price (K L : Finset V) :
    4^(K.card+L.card+1) * mean (evenCell K L a b) = 4 * 2^(K.card+L.card) := by
  rw [pow_succ',mul_assoc,show (4:ℝ) = 2*2 by norm_num,mul_pow,mul_assoc (2^(K.card+L.card)),
    mean_cell,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern
end
