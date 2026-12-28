module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Mark

/-! A mark on a word is read at every occurrence. The first member of a weakly ordered pair may be the very same occurrence as its second member. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late

open scoped ENNReal Classical

variable {I : Type} [DecidableEq I]

def census (x : I) (f : List I → ℕ) : List I → ℕ
  | [] => 0
  | i::w => (if i = x then f [] else 0) + census x (fun u => f (i::u)) w

theorem census_last (x : I) (f : List I → ℕ) (w : List I) (i : I) :
    census x f (w++[i]) = census x f w + if i=x then f w else 0 := by
  induction w generalizing f with
  | nil => simp [census]
  | cons j w ih =>
    simp only [List.cons_append,census,ih,Nat.add_assoc]

def tally (x : I) (P : List I → Prop) :=
  census x (fun v => if P v then 1 else 0)

def ordered (x y : I) (P : List I → Prop) :=
  census y (fun v => if P v then (v++[y]).count x else 0)

theorem tally_last (x : I) (P : List I → Prop) (w : List I) (i : I) :
    tally x P (w++[i]) = tally x P w + if i=x ∧ P w then 1 else 0 := by
  rw [tally,census_last]
  split_ifs <;> simp_all

theorem ordered_last (x y : I) (P : List I → Prop) (w : List I) (i : I) :
    ordered x y P (w++[i]) =
      ordered x y P w + if i=y ∧ P w then (w++[i]).count x else 0 := by
  rw [ordered,census_last]
  by_cases hi : i=y
  · simp [hi]
  simp [hi]

theorem tally_le (x : I) (P : List I → Prop) (w : List I) : tally x P w ≤ w.count x := by
  induction w using List.reverseRecOn with
  | nil => simp [tally,census]
  | append_singleton w i ih =>
    rw [tally_last,List.count_append]
    split
    · rename_i h
      simpa [h.1] using Nat.add_le_add_right ih 1
    omega

theorem tally_pair (x y : I) (P Q : List I → Prop) (w : List I) :
    tally x P w * tally y Q w ≤ ordered x y Q w + ordered y x P w := by
  induction w using List.reverseRecOn with
  | nil => simp [tally,ordered,census]
  | append_singleton w i ih =>
    rw [tally_last,tally_last,ordered_last,ordered_last]
    have hxi : tally x P w ≤ (w++[i]).count x := (tally_le ..).trans (by rw [List.count_append]; omega)
    have hyi : tally y Q (w++[i]) ≤ (w++[i]).count y := tally_le ..
    rw [tally_last] at hyi
    split_ifs at hyi ⊢ <;> simp only [Nat.add_mul,Nat.mul_add,Nat.mul_zero,Nat.zero_mul,
      Nat.mul_one,Nat.one_mul] <;> omega

theorem census_sum [Fintype I] (x : I) (f : List I → ℕ) (h : List I → ℝ≥0∞) :
    (∑' w : List I, (census x f w : ℝ≥0∞) * h w) =
      ∑' s : List I, ∑' t : List I, (f s : ℝ≥0∞) * h (s++x::t) := by
  have hc (w : List I) (p : List I → ℕ) :
      (∑' s : List I, ∑' t : List I, if s ++ x :: t = w then (p s:ℝ≥0∞) else 0) =
        census x p w := by
    induction w generalizing p with
    | nil => simp [census]
    | cons i w ih =>
      rw [NonGaussian.Bridge.tsum_list]
      have hs (j : I) : (∑' s : List I, ∑' t : List I,
          if (j::s) ++ x::t = i::w then (p (j::s):ℝ≥0∞) else 0) =
            if j=i then (census x (fun v => p (j::v)) w : ℝ≥0∞) else 0 := by
        by_cases hj : j=i
        · simp only [hj,List.cons_append,List.cons.injEq,true_and,ite_true,ih]
        · simp [hj]
      simp only [hs,Finset.sum_ite_eq',Finset.mem_univ,ite_true,List.nil_append,List.cons.injEq]
      by_cases hi : i=x
      · subst i
        simp [census]
      simp [hi,Ne.symm hi,census]
  have he (s t : List I) : (f s : ℝ≥0∞) * h (s++x::t) =
      ∑' w : List I, (if s++x::t = w then (f s:ℝ≥0∞) else 0) * h w := by
    rw [tsum_eq_single (s++x::t) fun w hw => by rw [ite_eq_right (Ne.symm hw),zero_mul],
      ite_eq_left rfl]
  simp only [he]
  simp only [fun s : List I => tsum_comm (f := fun t w : List I =>
    (if s++x::t = w then (f s:ℝ≥0∞) else 0) * h w)]
  symm
  rw [tsum_comm]
  exact tsum_congr fun w => by simp only [ENNReal.tsum_mul_right,hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late
