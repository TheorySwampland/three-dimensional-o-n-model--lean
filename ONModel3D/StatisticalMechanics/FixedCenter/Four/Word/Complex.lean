module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Absolute

/-! A complex field is dominated by the ferromagnetic field of the same modulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory

variable {V E : Type} [Fintype E] (χ : E → XY.Charge V)

def complexScore (w : E → ℂ) (θ : V → Circle) : ℝ :=
  ∑ e, (w e * (χ e θ : ℂ)).re

theorem complexScore_eq (w : E → ℂ) :
    complexScore χ w = score χ (fun e => ‖w e‖) (fun e => Circle.exp (w e).arg) := by
  funext θ
  unfold complexScore score
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [XY.re, ← Complex.re_ofReal_mul, Circle.coe_mul, Circle.coe_exp,
    mul_comm (χ e θ : ℂ), ← mul_assoc, Complex.norm_mul_exp_arg_mul_I]

theorem complexScore_real (A : E → ℝ) :
    complexScore χ (fun e => (A e : ℂ)) = score χ A 1 := by
  funext θ
  simp only [complexScore, score, Complex.re_ofReal_mul, Pi.one_apply, mul_one, XY.re]

variable [Fintype V]

theorem complex_coefficient (w : E → ℂ) (p : XY.Charge V) :
    ‖∫ θ, (p θ : ℂ) * (Real.exp (complexScore χ w θ) : ℂ) ∂XY.product V‖ ≤
      XY.coefficient χ (fun e => ‖w e‖) p := by
  rw [complexScore_eq]
  exact norm_constant χ (fun e => norm_nonneg (w e)) _ p

theorem signed_coefficient (A : E → ℝ) (p : XY.Charge V) :
    |XY.coefficient χ A p| ≤ XY.coefficient χ (fun e => |A e|) p := by
  have h := complex_coefficient χ (fun e => (A e : ℂ)) p
  rw [complexScore_real] at h
  change ‖constant χ A 1 p‖ ≤ _ at h
  simpa only [constant_one, Complex.norm_real, Real.norm_eq_abs] using h

variable {J : Type} [Fintype J] (ξ : J → XY.Charge V) {A : E → ℝ}

theorem complex_moment_le (hA : ∀ e, 0 ≤ A e) (w : J → ℂ) :
    (∫ θ, Real.exp (complexScore ξ w θ) ∂law χ A) ≤
      ∫ θ, XY.angleWeight ξ (fun j => ‖w j‖) 1 θ ∂law χ A := by
  rw [complexScore_eq]
  exact phase_le χ ξ hA (fun j => norm_nonneg (w j)) _

theorem signed_moment_le (hA : ∀ e, 0 ≤ A e) (b : J → ℝ) :
    (∫ θ, XY.angleWeight ξ b 1 θ ∂law χ A) ≤
      ∫ θ, XY.angleWeight ξ (fun j => |b j|) 1 θ ∂law χ A := by
  have h := complex_moment_le χ ξ hA (fun j => (b j : ℂ))
  simp only [complexScore_real, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
