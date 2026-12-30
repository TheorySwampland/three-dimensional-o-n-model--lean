module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A stretched exponential suited to the cubic separation estimate.
A logarithmic budget of size n squared allows an information density
of size n cubed. Products of the tests pay for sums of densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open Real

variable {x y a b : ℝ}

def meter (x : ℝ) : ℝ := exp ((max x 0) ^ (2/3 : ℝ))

theorem meter_continuous : Continuous meter :=
  Real.continuous_exp.comp ((Real.continuous_rpow_const (by norm_num : 0 ≤ (2/3:ℝ))).comp
    (continuous_id.max continuous_const))

theorem one_le_meter (x : ℝ) : 1 ≤ meter x :=
  Real.one_le_exp (Real.rpow_nonneg (le_max_right _ _) _)

theorem meter_pos (x : ℝ) : 0 < meter x := zero_lt_one.trans_le (one_le_meter x)

theorem meter_mono : Monotone meter := fun _ _ h =>
  exp_le_exp.mpr (Real.rpow_le_rpow (le_max_right _ _) (max_le_max h le_rfl) (by norm_num))

theorem meter_cube (hx : 0 ≤ x) : meter (x^3) = exp (x^2) := by
  rw [meter,max_eq_left (pow_nonneg hx 3),← Real.rpow_natCast_mul hx]
  norm_num

theorem meter_add (x y : ℝ) : meter (x+y) ≤ meter x * meter y := by
  rw [meter,meter,meter,← exp_add]
  have h : max (x+y) 0 ≤ max x 0 + max y 0 :=
    max_le (add_le_add (le_max_left ..) (le_max_left ..))
      (add_nonneg (le_max_right ..) (le_max_right ..))
  exact exp_le_exp.mpr ((Real.rpow_le_rpow (le_max_right _ _) h (by norm_num :
    0 ≤ (2/3:ℝ))).trans (Real.rpow_add_le_add_rpow (le_max_right ..) (le_max_right ..)
      (by norm_num) (by norm_num)))

theorem meter_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    meter (∑ i ∈ s, f i) ≤ ∏ i ∈ s, meter (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num [meter,Real.zero_rpow]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (meter_add ..).trans (mul_le_mul_of_nonneg_left ih (meter_pos _).le)

/-- Merge two bounds without any independence hypothesis. -/
theorem meter_average (ha : 0 < a) (hb : 0 < b) :
    meter ((x+y)/(a+b)) ≤ meter (x/a) + meter (y/b) := by
  let r := max (x/a) (y/b)
  have hx : x ≤ r*a := (div_le_iff₀ ha).mp (le_max_left ..)
  have hy : y ≤ r*b := (div_le_iff₀ hb).mp (le_max_right ..)
  have h : (x+y)/(a+b) ≤ r := (div_le_iff₀ (add_pos ha hb)).mpr
    (by rw [mul_add]; exact add_le_add hx hy)
  refine (meter_mono h).trans ?_
  rw [show r = max (x/a) (y/b) from rfl,meter_mono.map_max]
  exact max_le (le_add_of_nonneg_right (meter_pos _).le)
    (le_add_of_nonneg_left (meter_pos _).le)

theorem meter_of_exp (x : ℝ) : meter x ≤ exp 1 + exp x := by
  rcases le_total x 1 with h|h
  · refine (meter_mono h).trans (le_add_of_le_of_nonneg ?_ (exp_pos _).le)
    simp [meter]
  have hx := zero_le_one.trans h
  refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (exp_pos 1).le)
  rw [max_eq_left hx]
  exact Real.rpow_le_self_of_one_le h (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
