module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four.Bound

/-! Extract the partner of one physical label. A hit at a
double center leaves its second strand available to continue the
walk. The terminal field vertex never counts as a physical partner. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component

open StatisticalMechanics.Susceptibility.Average Trail
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

omit [Fintype V] [Fintype E] in
private theorem tally_star (X : List V) (y : V) : tally star X (some y) = 0 := by
  induction X with
  | nil => simp [tally]
  | cons x X ih => simp [tally_cons,Pi.add_apply,ih,star,token]

omit [Fintype V] [Fintype E] in
private theorem tally_absent (X : List V) (y : V) (h : y ∉ X) : tally some X (some y) = 0 := by
  induction X with
  | nil => simp [tally]
  | cons x X ih =>
    simp only [List.mem_cons,not_or] at h
    simp [tally_cons,Pi.add_apply,ih h.2,token,h.1]

omit [Fintype E] in
private theorem tally_total (X : List V) :
    ∑ y, tally some X (some y) = X.length := by
  induction X with
  | nil => simp [tally]
  | cons x X ih =>
    rw [tally_cons]
    simp only [Pi.add_apply,Finset.sum_add_distrib,ih,List.length_cons]
    simp [token,Pi.single_apply,add_comm]

omit [Fintype E] in
theorem count_total (Y n : List V) :
    ∑ y, (count some Y n (some y) : ℝ) = ((2 * Y.length + n.length : ℕ) : ℝ) := by
  rw [← Nat.cast_sum]
  simp only [count,Pi.add_apply,Finset.sum_add_distrib,tally_total,two_mul]

omit [Fintype V] [Fintype E] in
theorem counted {Y n : List V} {y : V} (h : 0 < count some Y n (some y)) :
    y ∈ Y ∨ y ∈ n := by
  by_contra! he
  simp [count,tally_absent _ _ he.1,tally_absent _ _ he.2] at h

omit [Fintype V] [Fintype E] in
theorem source_cons (X p Y n : List V) (x : V) :
    source X (x :: p) Y n = source X p Y n + token (some x) := by
  simp only [source,count,tally_cons]
  abel

omit [Fintype V] [Fintype E] in
theorem source_other (X p Y n : List V) (x : V) :
    source X p Y (x :: n) = source X p Y n + token none := by
  simp only [source,count,tally_cons,star]
  abel

/-- Terminal reading before the path to the chosen physical site. -/
def rest (X Y p n : List V) (y : V) :=
  tag R (source X p Y n) ((source Y n X p + token none) - token (some y))

theorem extract_row (X Y p n : List V) (x : V) :
    row R X Y (x :: p) n =
      (∑ y, (count some Y n (some y) : ℝ) • line R.base x y (rest R X Y p n y)) +
        endAt R x (row R X Y p n) := by
  rw [row,source_cons,source_other,extract,tag_ghost]
  have he (y : V) : (source Y n X p + token none : Option V → ℕ) (some y) = count some Y n (some y) := by
    simp only [source,Pi.add_apply]
    rw [show count star X p (some y) = 0 by simp [count,tally_star]]
    simp [token]
  simp only [he,rest,row,endAt]

omit [Fintype V] [Fintype E] in
theorem reduce {Y Y' n n' : List V} {y : V}
    (h : Y.Perm (y :: Y') ∧ n' = y :: n ∨ Y' = Y ∧ n.Perm (y :: n')) (f : V → Option V) :
    count f Y n = count f Y' n' + token (f y) := by
  rcases h with ⟨hy,rfl⟩|⟨rfl,hn⟩
  · rw [count_perm f hy (.refl n)]
    simp only [count,tally_cons]
    abel
  · rw [count_perm f (.refl _) hn]
    simp only [count,tally_cons]
    abel

theorem rest_eq (X p : List V) {Y Y' n n' : List V} {y : V}
    (h : Y.Perm (y :: Y') ∧ n' = y :: n ∨ Y' = Y ∧ n.Perm (y :: n')) :
    rest R X Y p n y = row R X Y' p n' := by
  have hp : source X p Y n = source X p Y' n' + token none := by
    rw [source,source,reduce h star,← add_assoc]
    rfl
  have hn : source Y n X p = source Y' n' X p + token (some y) := by
    rw [source,source,reduce h some,add_right_comm]
  rw [rest,hp,hn,add_right_comm _ (token (some y)),add_tsub_cancel_right,tag_ghost,row]

theorem endAt_row (X Y p n : List V) (x : V) :
    endAt R x (row R X Y p n) ≤ row R X Y (x :: p) n := by
  rw [extract_row]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun y _ =>
    smul_nonneg (Nat.cast_nonneg _) (line_nonneg _ (tag_nonneg R _ _) x y))

theorem line_row (X Y p n : List V) (x y : V) :
    line R.base x y (row R X Y p n) ≤ row R X Y (x :: p) (y :: n) := by
  rw [row,row,source_cons,source_cons,source_other,source_other,
    add_right_comm _ (token none),add_right_comm (source Y n X p) (token none),tag_ghost]
  exact line_tag R x y _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component
end
