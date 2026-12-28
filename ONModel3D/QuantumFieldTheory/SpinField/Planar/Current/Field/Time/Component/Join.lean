module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component.Definition

/-! Physical lines commute through the other half of a path.
Grow two arms from a common marked center and read them as a single
field-to-field path. A path with no field end admits erasure of the
field by a comparison of terminal partition weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component

open StatisticalMechanics.Susceptibility.Average Trail
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

theorem field_mono (x : V) (l : List V) : Monotone (toField R x l) := by
  induction l generalizing x with
  | nil => exact endAt_mono R x
  | cons y l ih => exact (line_mono R x y).comp (ih y)

theorem between_mono (x : V) (l : List V) (y : V) : Monotone (between R x l y) := by
  induction l generalizing x with
  | nil => exact line_mono R x y
  | cons z l ih => exact (line_mono R x z).comp (ih z)

theorem line_field (x y a : V) (l : List V) (F : Weight V) :
    line R.base x y (toField R a l F) = toField R a l (line R.base x y F) := by
  induction l generalizing a with
  | nil => exact line_endAt R x y a F
  | cons z l ih => rw [toField_cons,line_comm,ih,toField_cons]

theorem join (x : V) (l k : List V) :
    ∃ (y : V) (t : List V), (x :: (l ++ k)).Perm (y :: t) ∧
      ∀ F : Weight V, toField R x l (toField R x k F) = endAt R y (toField R y t F) := by
  induction l generalizing x k with
  | nil => exact ⟨x,k,.refl _,fun _ => rfl⟩
  | cons a l ih =>
    obtain ⟨y,t,hp,he⟩ := ih a (x :: k)
    refine ⟨y,t,List.Perm.trans ?_ hp,fun F => ?_⟩
    · exact (List.Perm.swap _ _ _).trans (List.perm_middle.symm.cons a)
    · rw [toField_cons,line_field,line_symm,← toField_cons,he]

theorem between_erase (x : V) (l : List V) (y : V) (F : Weight V) :
    between (erase R) x l y F = between R x l y F := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [between_cons,ih]
    rfl

theorem erase_le (x : V) (l : List V) (y : V) :
    between R x l y (partition R) full / R.Z 1 ≤
      between (erase R) x l y (partition (erase R)) full / (erase R).Z 1 := by
  rw [between_erase,div_le_div_iff₀ (R.Z_pos 1) ((erase R).Z_pos 1),mul_comm,mul_comm _ (R.Z 1)]
  have ht := between_mono R x l y (partition_compare R)
  rw [map_smul,map_smul] at ht
  exact ht full

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component
end
