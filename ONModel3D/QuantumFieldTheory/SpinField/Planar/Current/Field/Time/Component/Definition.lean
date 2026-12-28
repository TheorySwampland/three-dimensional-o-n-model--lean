module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Label

/-! A row has two strands at each charged center and one at each
ordinary endpoint. Each occurrence is a separate label, even at the
same site. Field paths are read with their terminal partition weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component

open StatisticalMechanics.Susceptibility.Average Trail
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

open NonGaussian.Bridge.Arm (labels)

/-- The physical moment. The missing charge goes to the common field vertex. -/
def value (X Y p n : List V) : ℝ :=
  R.read ((labels X ^ 2 * labels p) / (labels Y ^ 2 * labels n))

/-- Walk from a physical site through an ordered list of marks to the field. -/
def toField : V → List V → Module.End ℝ (Weight V)
  | x, [] => endAt R x
  | x, y :: l => (line R.base x y).comp (toField y l)

theorem toField_nil (x : V) (F : Weight V) : toField R x [] F = endAt R x F := rfl

theorem toField_cons (x y : V) (l : List V) (F : Weight V) :
    toField R x (y :: l) F = line R.base x y (toField R y l F) := rfl

/-- Walk from the first site to the last through ordered physical marks. -/
def between : V → List V → V → Module.End ℝ (Weight V)
  | x, [], z => line R.base x z
  | x, y :: l, z => (line R.base x y).comp (between y l z)

theorem between_nil (x z : V) (F : Weight V) :
    between R x [] z F = line R.base x z F := rfl

theorem between_cons (x y : V) (l : List V) (z : V) (F : Weight V) :
    between R x (y :: l) z F = line R.base x y (between R y l z F) := rfl

/-- Close a cycle in the field-free graph. For an open component
retain its ordered chain, including ordinary endpoints when present. -/
def Group (A B u v : List V) (c : ℝ) : Prop :=
  (u ++ v = [] ∧ A.length = B.length ∧ c = value (erase R) A B u v) ∨
  (∃ (x y : V) (l : List V), (u ++ v).Perm [x,y] ∧ (A ++ B).Perm l ∧
    c = between (erase R) x l y (partition (erase R)) full / (erase R).Z 1) ∨
  (∃ (x : V) (l : List V), (u ++ v).Perm [x] ∧ (A ++ B).Perm l ∧
    c = toField R x l (partition R) full / R.Z 1) ∨
  (u ++ v = [] ∧ ∃ (x : V) (l : List V), (A ++ B).Perm (x :: l) ∧
    c = endAt R x (toField R x l (partition R)) full / R.Z 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component
end
