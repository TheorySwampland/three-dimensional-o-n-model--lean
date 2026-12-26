module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Drop
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Sensitivity

/-! At unit radius the degree-two identity is exactly the sum of the field
and same-sign edge readings that controls the differential estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open PhaseDiagram
open QuantumFieldTheory.SpinField.NonGaussian
open Bridge Bridge.Sector

namespace Rotor

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

omit [DecidableEq V] in
theorem mixed_comm (x y : V) : R.mixed x y = R.mixed y x := by
  rw [mixed, mixed, mul_comm]

/-- Sum over arrows starting at x, counting each incident edge once. -/
theorem drive_jump (x : V) :
    (∑ y, R.base.jump x y * R.mixed x y) =
      (∑ e, R.near x e * R.mixed (R.u e) (R.v e)) / 2 := by
  rw [jump_sum R.base x (R.mixed x), Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  simp only [Bridge.Graph.head, Bridge.Graph.tail, XY.Current.rate, base, near,
    Bool.false_eq_true, ite_true, ite_false]
  by_cases h1 : R.u e = x
  · have h2 : R.v e ≠ x := fun h => R.off e (h1.trans h.symm)
    simp only [h1, ite_eq_right h2, ite_true, true_or, zero_add]
    ring
  by_cases h2 : R.v e = x
  · simp only [h2, ite_eq_right h1, ite_true, or_true, add_zero, R.mixed_comm x]
    ring
  simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_or.mpr ⟨h1,h2⟩), zero_mul,
    zero_add, zero_div]

theorem moving_one (x y : V) : R.moving x 1 y 1 = R.Z 1 * R.mixed x y := by
  have h := tagged_pair R.graph (extend_nonneg (q := (1:V → ℝ)) zero_le_one)
    (some y) (some x) none
  rw [← Pi.single_add] at h
  change R.moving x 1 y 1 = R.P y x 1 at h
  simp only [h, P_eq, Pi.one_apply, Real.sqrt_one, one_mul, weaken_one, R.mixed_comm y]

theorem flow_one (x : V) :
    Degree.flow R.graph (some x) none 1 1 = R.Z 1 * R.drive x / 2 := by
  have h : (1 : Option V → ℝ) = extend (1:V → ℝ) := extend_one.symm
  rw [Degree.flow, h, R.jump_split, moving_ghost R x 1 zero_le_one, sealed_one]
  change R.f x / 2 * (R.Z 1 * R.moment x 1) +
    ∑ y, R.base.jump x y * R.moving x 1 y 1 = _
  simp only [moving_one]
  have he : ∑ y, R.base.jump x y * (R.Z 1 * R.mixed x y) =
      R.Z 1 * ∑ y, R.base.jump x y * R.mixed x y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he, drive_jump, drive]
  ring

theorem drive_bound {L : ℝ} (h : R.Limited L) (x : V) :
    R.drive x ≤ 2 * Degree.allowance L 1 * R.moment x 2 := by
  have hs := Degree.flow_bound R.graph (q := 1) zero_le_one
    (fun y => by norm_num) (show some x ≠ none by simp) (R.jump_limit h x) 1
  have he : Degree.mass R.graph (some x) none 2 1 = R.Z 1 * R.moment x 2 := by
    have h1 := R.sealed_one x 2
    simpa only [sealed, ContinuousMap.coe_mk, extend_one] using h1
  rw [Pi.one_apply, one_mul, R.flow_one, he] at hs
  apply le_of_mul_le_mul_left _ (R.Z_pos 1)
  linarith only [hs]

end Rotor

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
