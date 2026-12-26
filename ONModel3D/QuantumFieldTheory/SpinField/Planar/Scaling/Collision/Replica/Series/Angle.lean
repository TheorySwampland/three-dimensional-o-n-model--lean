module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Series.Definition

/-! Expand the vertical interaction with the two edge orientations
kept separate. The two counts have the same signed scalar weight.
The sum takes place first on the original circle-valued spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open StatisticalMechanics.PhaseDiagram
open XY.Current (monomial direction generating complexTest)
open Collision.Group (Counts)

variable {I J : Type}

def orientations (I : Type) : Counts I ≃ (XY.Current.Arrow I → ℕ) where
  toFun m a := if a.2 then m.1 a.1 else m.2 a.1
  invFun n := (fun i => n (i,true),fun i => n (i,false))
  left_inv _ := rfl
  right_inv _ := by funext a; rcases a with ⟨i,(_|_)⟩ <;> rfl

variable [Fintype I]

theorem orientation_weight (v : I → ℝ) (m : Counts I) :
    XY.Current.weight (XY.Current.rate (fun i => 2 * v i)) (orientations I m) =
      Group.rate v m := by
  simp only [Group.rate,XY.Current.weight,Fintype.prod_prod_type,Fintype.prod_bool,
    ← Finset.prod_mul_distrib,XY.Current.rate,mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))]
  rfl

theorem orientation_charge (q : I → XY.Charge J) (m : Counts I) :
    monomial (direction q) (orientations I m) = monomial q m.1 / monomial q m.2 := by
  simp only [monomial,Fintype.prod_prod_type,Fintype.prod_bool,← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change q i ^ m.1 i * (q i)⁻¹ ^ m.2 i = _
  rw [inv_pow,div_eq_mul_inv]

theorem orientation_series (q : I → XY.Charge J) (v : I → ℝ) :
    HasSum (fun m : Counts I => Group.rate v m •
        complexTest (monomial q m.1 / monomial q m.2))
      (generating (direction q) (XY.Current.rate (fun i => 2 * v i))) := by
  have h := (orientations I).hasSum_iff.mpr
    (XY.Current.generating_series (direction q) (XY.Current.rate (fun i => 2 * v i)))
  simpa only [Function.comp_def,orientation_weight,orientation_charge] using h

/-- The power series is valid even when different sites have
different signs. The phase c may contain any fixed external legs. -/
theorem hasSum_angle (v : I → ℝ) (z : I → Circle) (c : Circle) :
    HasSum (fun m : Counts I => Group.rate v m * XY.re (c *
        (monomial XY.evaluation m.1 / monomial XY.evaluation m.2) z))
      (XY.re c * Real.exp (∑ i, v i * (2 * XY.re (z i)))) := by
  have h := (ContinuousMap.evalCLM ℝ z).hasSum (orientation_series XY.evaluation v)
  have he : XY.angleWeight XY.evaluation (fun i => 2 * v i) 1 z = Real.exp (∑ i, v i * (2 * XY.re (z i))) := by
    simp only [XY.angleWeight,Pi.one_apply,mul_one]
    refine congrArg Real.exp (Finset.sum_congr rfl fun i _ => ?_)
    change 2 * v i * XY.re (z i) = _
    ring
  simp only [ContinuousMap.evalCLM_apply,XY.Current.generating_angle,he,
    ContinuousMap.smul_apply,XY.Current.complexTest_apply,Complex.real_smul] at h
  have hr := Complex.hasSum_re (h.mul_left (c : ℂ))
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at hr
  refine hr.congr_fun fun m => ?_
  rw [mul_left_comm (c : ℂ),Complex.re_ofReal_mul,XY.re,Circle.coe_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
end
