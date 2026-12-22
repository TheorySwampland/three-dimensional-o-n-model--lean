module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Joint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Arrow

/-! Integer orientation counts of `switch/identity.md`. A Boolean
direction is chosen for each numbered copy, including when the same
bond occurs at multiple positions in the list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation

open StatisticalMechanics.PhaseDiagram XY
open scoped Classical

variable {I : Type}

/-- Internal character of a list of oriented, labelled bonds. -/
def internal (l : List (I × I)) (t : Fin l.length → Bool) : Charge I :=
  ∏ i, Current.direction (fun e : I × I => evaluation e.1 / evaluation e.2) (l.get i,t i)

/-- Number of direction assignments balancing all external labels. -/
def count (l : List (I × I)) (p : Charge I) : ℕ :=
  (Finset.univ.filter fun t => p * internal l t = 1).card

theorem internal_cons (l : List (I × I)) (u v : I) (d : Bool) (t : Fin l.length → Bool) :
    internal ((u,v)::l) (Fin.cons d t) =
      (if d then evaluation u / evaluation v else evaluation v / evaluation u) * internal l t := by
  rw [internal]
  erw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  cases d
  · change (evaluation u / evaluation v)⁻¹ * internal l t =
      (evaluation v / evaluation u) * internal l t
    rw [inv_div]
  · rfl

theorem count_cons (l : List (I × I)) (p : Charge I) (u v : I) :
    count ((u,v)::l) p = count l (p * (evaluation u / evaluation v)) +
      count l (p * (evaluation v / evaluation u)) := by
  let e := Fin.consEquiv (fun _ : Fin (l.length+1) => Bool)
  simp only [count,Finset.card_filter]
  erw [← Equiv.sum_comp e,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [e,Fin.consEquiv_apply,internal_cons,Bool.false_eq_true,ite_false,ite_true,← mul_assoc]

theorem count_le (l : List (I × I)) (p : Charge I) :
    count l p ≤ 2 ^ l.length := by
  unfold count
  exact (Finset.card_le_univ _).trans_eq (by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin])

variable [Fintype I]

/-- The normalized cosine insertion appearing in the doubled expansion
is the count divided by the number of choices of directions. -/
theorem count_eq (l : List (I × I)) (p : Charge I) :
    (count l p : ℝ) = 2 ^ l.length * orient l p := by
  induction l generalizing p with
  | nil =>
    rw [orient_nil]
    split <;> simp_all [count,internal]
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    rw [count_cons,Nat.cast_add,ih,ih,List.length_cons,pow_succ,mul_assoc,orient_cons,mul_add]

theorem orient_le_one (l : List (I × I)) (p : Charge I) : orient l p ≤ 1 := by
  apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ) ^ l.length by positivity)
  rw [← count_eq,mul_one]
  exact_mod_cast count_le l p

theorem count_visit_le (l : List (I × I)) (a b x : I) :
    count l (evaluation a * evaluation b / evaluation x ^ 2) ≤
      count l (evaluation a / evaluation b) := by
  have h := mul_le_mul_of_nonneg_left (orient_visit_le l a b x)
    (show 0 ≤ (2 : ℝ) ^ l.length by positivity)
  rw [← count_eq,← count_eq] at h
  exact_mod_cast h

theorem count_triangle (l : List (I × I)) (a b c d : I) :
    count l (four a b c d) ≤ count l (four a c b d) + count l (four a d b c) := by
  have h := mul_le_mul_of_nonneg_left (orient_triangle l a b c d)
    (show 0 ≤ (2 : ℝ) ^ l.length by positivity)
  rw [mul_add,← count_eq,← count_eq,← count_eq] at h
  exact_mod_cast h

theorem count_joint_le (l : List (I × I)) (a b c d x : I) :
    count l (collect a b c d x) + count l (four a b c d) ≤
      count l (four a c b d) + count l (four a d b c) := by
  have h := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp (orient_joint_le l a b c d x))
    (show 0 ≤ (2 : ℝ) ^ l.length by positivity)
  rw [mul_add,mul_add,← count_eq,← count_eq,← count_eq,← count_eq] at h
  exact_mod_cast h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation
end
