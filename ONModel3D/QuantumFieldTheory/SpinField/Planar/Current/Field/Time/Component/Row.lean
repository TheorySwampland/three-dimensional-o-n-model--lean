module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component.Definition

/-! Physical lists are first lifted to one common field vertex.
The lift is valid on the full radius cube, so a residual row can
be compared with its complete magnetic moment after any prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component

open StatisticalMechanics.Susceptibility.Average Trail
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

open NonGaussian.Bridge
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open StatisticalMechanics.PhaseDiagram.XY.Current (monomial monomial_zero monomial_single monomial_mul)

def tally (f : V → Option V) (X : List V) : Option V → ℕ :=
  (X.map fun x => token (f x)).sum

def count (f : V → Option V) (X p : List V) :=
  tally f X + tally f X + tally f p

def star (_ : V) : Option V := none

def source (X p Y n : List V) := count some X p + count star Y n

def row (X Y p n : List V) :=
  tag R (source X p Y n) (source Y n X p)

omit [Fintype V] [Fintype E] in
theorem tally_cons (f : V → Option V) (x : V) (X : List V) :
    tally f (x :: X) = token (f x) + tally f X := by simp [tally]

omit [Fintype V] [Fintype E] in
theorem count_perm {X X' p p' : List V} (f : V → Option V) (hx : X.Perm X') (hp : p.Perm p') :
    count f X p = count f X' p' := by
  have he {l k : List V} (h : l.Perm k) : tally f l = tally f k :=
    (h.map fun x => token (f x)).sum_eq
  rw [count,he hx,he hp,count]

theorem row_perm {X X' Y Y' p p' n n' : List V} (hx : X.Perm X') (hy : Y.Perm Y')
    (hp : p.Perm p') (hn : n.Perm n') :
    row R X Y p n = row R X' Y' p' n' := by
  simp only [row,source,count_perm _ hx hp,count_perm _ hy hn]

theorem row_comm (X Y p n : List V) : row R X Y p n = row R Y X n p := tag_comm R _ _

theorem row_double (x : V) (X Y p n : List V) :
    row R (x :: X) Y p n = row R X Y (x :: x :: p) n := by
  have he (f : V → Option V) : count f (x :: X) p = count f X (x :: x :: p) := by
    simp only [count,tally_cons]
    abel
  simp only [row,source,he]

theorem row_empty : row R [] [] [] [] = partition R := by
  simp [row,source,count,tally,partition]

theorem row_nonneg (X Y p n : List V) : 0 ≤ row R X Y p n := tag_nonneg R _ _

omit [Fintype E] in
private theorem tally_relative (X : List V) (z : Option V → Circle) :
    monomial evaluation (tally some X) z / monomial evaluation (tally star X) z =
      Arm.labels X (Rotor.relative V z) := by
  induction X with
  | nil => simp [tally,monomial_zero]
  | cons x X ih =>
    rw [tally_cons,tally_cons,monomial_mul,monomial_mul,token,token,monomial_single,
      monomial_single,pow_one,pow_one,Arm.labels_cons]
    change (z (some x) * _)/(z none * _) = z (some x)/z none * _
    rw [← div_mul_div_comm]
    exact congrArg (_ * ·) ih

omit [Fintype E] in
private theorem count_relative (X p : List V) (z : Option V → Circle) :
    monomial evaluation (count some X p) z / monomial evaluation (count star X p) z =
      (Arm.labels X ^ 2 * Arm.labels p) (Rotor.relative V z) := by
  simp only [count,monomial_mul,sq]
  let M := fun f l => monomial evaluation (tally (V := V) f l) z
  change M some X * M some X * M some p / (M star X * M star X * M star p) =
    Arm.labels X (Rotor.relative V z) * Arm.labels X (Rotor.relative V z) *
      Arm.labels p (Rotor.relative V z)
  unfold M
  rw [← div_mul_div_comm,← div_mul_div_comm,tally_relative,tally_relative]

theorem residual_value (X Y p n : List V) :
    Sector.residual R.graph 1 (source X p Y n) (source Y n X p) = value R X Y p n := by
  rw [Sector.residual_one,value]
  refine Ghost.read R _ _ fun z => ?_
  simp only [source,monomial_mul]
  let M := fun f l k => monomial evaluation (count (V := V) f l k) z
  change M some X p * M star Y n / (M some Y n * M star X p) =
    (Arm.labels X ^ 2 * Arm.labels p) (Rotor.relative V z) /
      (Arm.labels Y ^ 2 * Arm.labels n) (Rotor.relative V z)
  unfold M
  rw [← count_relative,← count_relative,div_div_div_eq]
  exact congrArg₂ (· / ·) rfl (mul_comm ..)

theorem row_full (X Y p n : List V) :
    row R X Y p n full = R.Z 1 * value R X Y p n := by
  rw [row,tag_full,residual_value]

theorem row_upper (X Y p n : List V) :
    row R X Y p n ≤ value R X Y p n • partition R := by
  rw [← residual_value]
  exact tag_le R _ _

omit [DecidableEq V] in
theorem value_nonneg (X Y p n : List V) : 0 ≤ value R X Y p n := R.read_nonneg _

theorem value_comm (X Y p n : List V) : value R X Y p n = value R Y X n p := by
  apply mul_left_cancel₀ (R.Z_pos 1).ne'
  rw [← row_full,← row_full,row_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component
end
