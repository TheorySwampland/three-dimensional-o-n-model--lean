module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component.Selection

/-! A pair of sampled negative labels may both be left at a positive
double center. Two direct arms give a marked line without a field. If
an arm is matched to the field, the remaining charge is kept intact. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open NonGaussian Bridge Sector
open StatisticalMechanics.Susceptibility.Average Trail
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Component (between between_cons between_nil initial initial_apply initial_mono erase_le)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

private theorem terminal (x : V) :
    endAt R x (partition R) ≤ R.moment x 1 • partition R := by
  rw [endAt_one,tag_comm,← Ghost.field,← residual_single]
  exact tag_le R _ _

private theorem initial_field (x : V) :
    initial R (endAt R x (partition R)) = R.moment x 1 := by
  rw [initial_apply,one_full,mul_div_cancel_left₀ _ (R.Z_pos _).ne']

omit [DecidableEq V] in
private theorem initial_tag (p n : Option V → ℕ) :
    initial R (tag R p n) = residual R.graph 1 p n := by
  rw [initial_apply,tag_full,mul_div_cancel_left₀ _ (R.Z_pos _).ne']

theorem ordinary_upper (x y : V) :
    R.read (evaluation x / evaluation y) ≤
      Bridge.response R.base 1 x y + R.moment x 1 * R.moment y 1 := by
  rw [← Ghost.ordinary,← residual_single,← initial_tag]
  change initial R (tag R (token (some x)) (token (some y))) ≤ _
  rw [pair,map_add]
  refine add_le_add ?_ ?_
  · have h := Exchange.line_upper R.base R.field zero_le_one full x y
    rw [partition_one,partition_apply,mul_comm] at h
    rw [initial_apply]
    exact (div_le_iff₀ (R.Z_pos _)).mpr h
  · have h := initial_mono R (endAt_mono R x (terminal R y))
    rw [map_smul,map_smul,smul_eq_mul,initial_field,mul_comm] at h
    exact h

omit [DecidableEq V] in
theorem two_ordinary (x y z : V) :
    pairResponse R.graph 1 (some x) (some y) (some z) =
      R.read (evaluation z ^ 2 / (evaluation x * evaluation y)) := by
  simp only [pairResponse_eq,Pi.one_apply,Real.sqrt_one,one_mul,Graph.weaken_one]
  rw [← read_inv R,inv_div]
  refine Ghost.read R _ _ fun a => ?_
  change a (some x) * a (some y) / a (some z)^2 =
    (a (some x) / a none * (a (some y) / a none)) / (a (some z) / a none)^2
  rw [div_pow,div_mul_div_comm,← sq,div_div_div_cancel_right]

private theorem join_charge (x y z : V) :
    initial R (line R.base x z (tag R (token (some y)) (token (some z)))) ≤
      between (erase R) x [z] y (partition (erase R)) full / (erase R).Z 1 +
      R.moment y 1 * fromSite R x (time z) := by
  rw [pair,map_add,map_add]
  refine add_le_add ?_ ?_
  · rw [line_symm R.base y z]
    exact erase_le R x [z] y
  · have h := initial_mono R (line_mono R x z (endAt_mono R z (terminal R y)))
    rw [map_smul,map_smul,map_smul,smul_eq_mul] at h
    rw [endAt_comm R y z,fromSite_first]
    exact h

theorem pair_upper (x y z : V) :
    R.read (evaluation z ^ 2 / (evaluation x * evaluation y)) ≤
      2 * (between (erase R) x [z] y (partition (erase R)) full / (erase R).Z 1 +
        R.moment y 1 * fromSite R x (time z)) +
      R.moment x 1 * R.read (evaluation z ^ 2 / evaluation y) := by
  rw [← two_ordinary,← residual_pair _ zero_le_one,← initial_tag]
  change initial R (tag R (token (some y) + token (some x))
    (token (some z) + token (some z))) ≤ _
  rw [extract_two,map_add,map_smul,smul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (join_charge R x y z) zero_le_two) ?_
  have h := initial_mono R (endAt_mono R x (tag_le R
    (token (some y) + token none) (token (some z) + token (some z))))
  rw [map_smul,map_smul,smul_eq_mul,initial_field,mul_comm] at h
  rw [← Ghost.leg,← residual_pair _ zero_le_one]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
