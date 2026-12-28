module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component.Definition
public import Mathlib.Data.List.Permutation

/-! Insert one mark in each possible position along the same physical path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open NonGaussian.Bridge StatisticalMechanics.Susceptibility.Average Trail

open Component (toField toField_nil toField_cons)

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

/-- Time already spent at a vertex, starting from the squared radii q. -/
def elapsed (q : Radius V) (x : V) : Weight V := q.val x • (1 : Weight V) - radius x

omit [DecidableEq V] [Fintype V] in
theorem elapsed_full (x : V) : elapsed full x = time x := by
  change (1 : ℝ) • (1 : Weight V) - radius x = _
  rw [one_smul,time]

omit [DecidableEq V] [Fintype V] in
theorem elapsed_apply (q r : Radius V) (x : V) : elapsed q x r = q.val x - r.val x := by
  rw [elapsed,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,
    ContinuousMap.one_apply,mul_one]
  rfl

theorem elapsed_route (g : NonGaussian.Bridge.Graph V E) (f : V → ℝ) (q : Radius V) (x y : V) (F : Weight V) :
    route g f y (elapsed q x * F) = elapsed q x * route g f y F +
      line g y x (route g f x F) := by
  rw [elapsed,sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,sub_mul,
    smul_mul_assoc,one_mul,← mark_route]
  abel

theorem elapsed_line (g : NonGaussian.Bridge.Graph V E) (q : Radius V) (x y z : V) (F : Weight V) :
    line g y z (elapsed q x * F) = elapsed q x * line g y z F +
      line g y x (line g x z F) :=
  elapsed_route g (Pi.single z 1) q x y F

theorem elapsed_endAt (q : Radius V) (x y : V) (F : Weight V) :
    endAt R y (elapsed q x * F) = elapsed q x * endAt R y F +
      line R.base y x (endAt R x F) :=
  elapsed_route R.base (half R) q x y F

/-- Ordered segments from the field back to the field. With no marks
the two ends remain joined by a single ordered physical path. -/
def fromField : List V → Module.End ℝ (Weight V)
  | [] => field R.base (half R)
  | y :: l => (endAt R y).comp (toField R y l)

theorem fromField_nil (F : Weight V) : fromField R [] F = field R.base (half R) F := rfl

theorem fromField_cons (y : V) (l : List V) (F : Weight V) :
    fromField R (y :: l) F = endAt R y (toField R y l F) := rfl

/-- Each extra mark cuts exactly one segment. Inserting into a list
retains multiplicities when several marks are at the same vertex. -/
theorem insert_site (q : Radius V) (x y : V) (l : List V) (F : Weight V) :
    toField R y l (elapsed q x * F) = elapsed q x * toField R y l F +
      ((List.permutations'Aux x l).map fun k => toField R y k F).sum := by
  induction l generalizing y with
  | nil =>
    simp only [List.permutations'Aux,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,toField_nil,toField_cons,elapsed_endAt]
  | cons z l ih =>
    rw [toField_cons,ih,map_add,elapsed_line,map_list_sum]
    simp only [List.permutations'Aux,List.map_cons,List.map_map,List.sum_cons,
      Function.comp_def,toField_cons,add_assoc]

theorem insert_field (q : Radius V) (x : V) (l : List V) (F : Weight V) :
    fromField R l (elapsed q x * F) = elapsed q x * fromField R l F +
      ((List.permutations'Aux x l).map fun k => fromField R k F).sum := by
  cases l with
  | nil =>
    simp only [List.permutations'Aux,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,fromField_nil,fromField_cons,toField_nil,endAt]
    rw [elapsed,sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,sub_mul,
      smul_mul_assoc,one_mul,← mark_field]
    abel
  | cons y l =>
    rw [fromField_cons,insert_site,map_add,elapsed_endAt,map_list_sum,
      line_symm R.base y x,line_endAt]
    simp only [List.permutations'Aux,List.map_cons,List.map_map,List.sum_cons,
      Function.comp_def,fromField_cons,toField_cons,add_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
