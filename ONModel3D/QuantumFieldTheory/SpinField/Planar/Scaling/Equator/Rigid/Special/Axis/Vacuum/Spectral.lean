module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Pulse.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! Testing the first absolute logarithmic moment at the multiplicative
parameters 1 + 2⁻ⁿ. These are the parameters at which the half-sided
modular ratio gives exact dyadic translations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Logarithm
open UniqueCFT.Geometry.Wedge MeasureTheory
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E}

private theorem cos_eq (S : StandardSubspace E) (x : E) (t : ℝ) :
    Integrable (fun s => Real.cos (t * angular s.val)) (spectral S x) ∧
    (∫ s, Real.cos (t * angular s.val) ∂spectral S x) = (⟪x,motion S t x⟫_ℂ).re := by
  have he (a : ℝ) :
      (Complex.exp (t * (Complex.I * a))).re = Real.cos (t * a) := by
    rw [mul_comm Complex.I, ← mul_assoc, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hi : Integrable (fun s => Complex.exp (t * (Complex.I * angular s.val))) (spectral S x) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (.of_forall fun s => (norm_phase t _).le)
    apply Measurable.aestronglyMeasurable
    unfold angular logRatio
    fun_prop
  rw [motion_integral]
  simp only [← he]
  exact ⟨hi.re, integral_re hi⟩

theorem cost_eq (S : StandardSubspace E) (x : E) (n : ℕ) :
    (∫ s, Pulse.cost n (angular s.val) ∂spectral S x) =
      (2:ℝ)^n * dist (motion S (Pulse.step n) x) x ^ 2 := by
  obtain ⟨hi,he⟩ := cos_eq S x (Pulse.step n)
  unfold Pulse.cost
  rw [integral_const_mul, integral_sub (integrable_const _) (hi.const_mul 2), integral_const_mul,
    integral_const, smul_eq_mul, spectral_mass, he, dist_comm, dist_eq_norm,
    norm_sub_sq (𝕜 := ℂ), LinearIsometry.norm_map]
  change _ = (2:ℝ)^n * (‖x‖^2 - 2*(⟪x,motion S (Pulse.step n) x⟫_ℂ).re + ‖x‖^2)
  ring

theorem sampled (h : StandardAt M Ω) (x : E) :
    Integrable (fun s => angular s.val) (spectral (standard h.1 h.2) x) ↔
      Bounded (fun n => boostAt Ω M (1 + ((2:ℝ)^n)⁻¹)) x := by
  let S := standard h.1 h.2
  have hf : Measurable (fun s : spectrum ℝ (transform S) => angular s.val) := by
    unfold angular logRatio
    fun_prop
  have he (n : ℕ) : boostAt Ω M (1 + ((2:ℝ)^n)⁻¹) x = motion S (Pulse.step n) x := by
    rw [boostAt_eq h]
    rfl
  rw [Pulse.integrable_iff hf, Bounded]
  simp only [cost_eq, he, S]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum
