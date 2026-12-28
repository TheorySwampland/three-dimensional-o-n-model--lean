module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Expectation

/-! The neutral two-charge reading splits according to whether two,
one or zero of the labeled lines connect the two physical sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open NonGaussian.Bridge StatisticalMechanics
open Susceptibility.Average
open PhaseDiagram.XY (evaluation)
open PhaseDiagram.XY.Current (monomial_mul monomial_single)

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

def neutral (x y : V) := R.read (evaluation x ^ 2 / evaluation y ^ 2)

def direct (x y : V) :=
  2 * line R.base x y (line R.base x y (partition R)) full / R.Z 1

def disjoint (x y : V) :=
  endAt R x (endAt R x (endAt R y (endAt R y (partition R)))) full / R.Z 1

theorem neutral_tag (x y : V) :
    tag R (token (some x) + token (some x)) (token (some y) + token (some y)) full =
      R.Z 1 * neutral R x y := by
  rw [tag_full,Sector.residual_one]
  simp only [token,monomial_mul,monomial_single,pow_one,← sq]
  refine congrArg (R.Z 1 * ·) (Ghost.read R _ (evaluation x ^ 2 / evaluation y ^ 2) fun z => ?_)
  change z (some x)^2 / z (some y)^2 =
    (z (some x) / z none)^2 / (z (some y) / z none)^2
  rw [div_pow,div_pow,div_div_div_cancel_right]

theorem neutral_split (x y : V) :
    neutral R x y = direct R x y + expectation R (time x * time y) + disjoint R x y := by
  rw [second,direct,disjoint,← add_div,← add_div,eq_div_iff (R.Z_pos 1).ne',
    mul_comm,← neutral_tag,pair_twice]
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]

theorem disjoint_upper (x y : V) : disjoint R x y ≤ R.moment x 2 * R.moment y 2 := by
  have ht := endAt_mono R x (endAt_mono R x (two_upper R y))
  rw [map_smul,map_smul] at ht
  rw [disjoint,div_le_iff₀ (R.Z_pos 1)]
  refine (ht full).trans_eq ?_
  change (R.moment y 2 • endAt R x (endAt R x (partition R))) full = _
  rw [ContinuousMap.smul_apply,smul_eq_mul,two_full]
  ring

theorem line_mono (x y : V) : Monotone (line R.base x y) := by
  intro F G h
  rw [← sub_nonneg,← map_sub]
  exact line_nonneg _ (sub_nonneg.mpr h) _ _

theorem second_le_neutral (x y : V) : expectation R (time x * time y) ≤ neutral R x y := by
  have hd : 0 ≤ direct R x y := div_nonneg
    (mul_nonneg zero_le_two (line_nonneg _ (line_nonneg _ (partition_nonneg R) x y) x y full))
    (R.Z_pos 1).le
  have hs : 0 ≤ disjoint R x y := div_nonneg
    (endAt_nonneg R x (endAt_nonneg R x (endAt_nonneg R y
      (endAt_nonneg R y (partition_nonneg R)))) full) (R.Z_pos 1).le
  rw [neutral_split]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left hd) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
end
