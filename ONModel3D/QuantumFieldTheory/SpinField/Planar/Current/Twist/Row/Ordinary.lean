module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Restore
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Visit
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Identity

/-! Replace an ordinary zero-field leg by a transverse leg and a
magnetic continuation in the true field, retaining the radii left by
the first part of the path. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open NonGaussian.Bridge StatisticalMechanics PhaseDiagram Susceptibility.Average
open FixedCenter.Large.Plane (charge)
open Rotor (extend)

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)
    {q : V → ℝ} {m : ℝ}

private theorem zero_field (q : V → ℝ) (p : XY.Charge V) :
    XY.fourier (charge R.u R.v) (Sum.elim (R.base.weaken q) (fun _ => 0)) p =
      XY.fourier R.base.charge (R.base.weaken q) p := by
  have he (z : V → Circle) :
      XY.angleWeight (charge R.u R.v) (Sum.elim (R.base.weaken q) (fun _ => 0)) 1 z =
      XY.angleWeight R.base.charge (R.base.weaken q) 1 z := by
    rw [XY.angleWeight, Fintype.sum_sum_type, XY.angleWeight]
    simp only [Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
    rfl
  simp only [XY.fourier, XY.coefficient, XY.partition, he]

theorem ordinary_le (q : V → ℝ) (x y : V) :
    response R.base q x y ≤ response R.graph (extend q) (some x) (some y) := by
  rw [response, response, R.fourier_relative q _ (XY.evaluation x / XY.evaluation y)
    (fun _ => (div_div_div_cancel_right ..).symm), ← zero_field]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine FixedCenter.Four.Word.fourier_mono _ ?_ (B := (R.weaken q).rate) ?_ _
  · rintro (e | i)
    · exact R.base.weaken_nonneg q e
    · exact le_rfl
  rintro (e | i)
  · exact le_rfl
  exact (R.weaken q).field i

theorem field_le (hu : q ≤ 1) (y : V) :
    response R.graph (extend q) (some y) none ≤ R.moment y 1 := by
  have he := response_mono R.graph (Rotor.extend_mono hu) (some y) none
  rw [Rotor.response_field (q := 1), Pi.one_apply, Real.sqrt_one, one_mul, Rotor.weaken_one] at he
  exact he

variable [DecidableEq V]

theorem ordinary_cost (A : Finset V) (hq : 0 ≤ q) (hu : q ≤ 1) (x y : V)
    (hm : R.moment y 1 ≤ m) :
    (hole R A).Z q * response R.base q x y ≤ Imaginary.green R y x q + m * R.M x q := by
  refine (mul_le_mul (hole_Z R A q) (ordinary_le R q x y) (response_nonneg ..)
    (R.Z_pos _).le).trans ?_
  have hp := pairResponse_le_product R.graph (Rotor.extend_nonneg hq) (some x) (some y) none
  rw [response_comm _ _ none] at hp
  have h := hp.trans (mul_le_mul_of_nonneg_left ((field_le R hu y).trans hm) (response_nonneg ..))
  change R.P x y q / R.Z q ≤ _ at h
  have hc := (div_le_iff₀ (R.Z_pos _)).mp h
  have hx : R.M x q = R.Z q * response R.graph (extend q) (some x) none := source_eq ..
  have he : Imaginary.green R y x q =
      R.Z q * response R.graph (extend q) (some x) (some y) - R.P x y q :=
    congrArg (· - R.P x y q) (source_eq ..)
  rw [he,hx]
  linarith only [hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
