module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component.Definition

/-! A prescribed order of physical marks gives a positive operator.
Reading the marks in reverse keeps the same operator. The product of
all times pays for this order even if some marks coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum

open StatisticalMechanics.Susceptibility.Average Trail Component

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (R : Rotor V E) {F : Weight V}

theorem between_nonneg (x : V) (l : List V) (y : V) (hF : 0 ≤ F) :
    0 ≤ between R x l y F := by
  induction l generalizing x with
  | nil => exact line_nonneg _ hF x y
  | cons z l ih => exact line_nonneg _ (ih z) x z

theorem between_comm (x : V) (l : List V) (y u v : V) (F : Weight V) :
    between R x l y (line R.base u v F) = line R.base u v (between R x l y F) := by
  induction l generalizing x with
  | nil => exact line_comm R.base x y u v F
  | cons z l ih => rw [between_cons,between_cons,ih,line_comm]

theorem between_append (x : V) (l : List V) (z : V) (r : List V) (y : V) (F : Weight V) :
    between R x (l ++ z :: r) y F = between R x l z (between R z r y F) := by
  induction l generalizing x with
  | nil => rfl
  | cons u l ih => rw [List.cons_append,between_cons,between_cons,ih]

theorem between_reverse (x : V) (l : List V) (y : V) (F : Weight V) :
    between R x l y F = between R y l.reverse x F := by
  induction l generalizing x with
  | nil => exact line_symm R.base x y F
  | cons z l ih =>
    rw [List.reverse_cons,between_append,between_nil,between_comm,between_cons,ih,line_symm]

theorem line_time (x i y : V) (F : Weight V) :
    line R.base x y (time i * F) =
      time i * line R.base x y F + line R.base x i (line R.base i y F) := by
  rw [time,sub_mul,one_mul,map_sub,sub_mul,one_mul]
  have h := mark_route R.base (Pi.single y 1) x i F
  change radius i * line R.base x y F - line R.base x y (radius i * F) =
    line R.base x i (line R.base i y F) at h
  rw [← h]
  abel

omit [DecidableEq V] [Fintype V] in
theorem time_prod (l : List V) : 0 ≤ (l.map time).prod := by
  induction l with
  | nil => exact zero_le_one
  | cons i l ih => exact mul_nonneg (time_nonneg i) ih

theorem between_le (x : V) (l : List V) (y : V) (hF : 0 ≤ F) :
    between R x l y F ≤ line R.base x y ((l.map time).prod * F) := by
  induction l generalizing x with
  | nil => rw [between_nil,List.map_nil,List.prod_nil,one_mul]
  | cons z l ih =>
    rw [between_cons,List.map_cons,List.prod_cons,mul_assoc,line_time]
    exact (line_mono R x z (ih z)).trans (le_add_of_nonneg_left
      (mul_nonneg (time_nonneg z) (line_nonneg _ (mul_nonneg (time_prod l) hF) x y)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum
