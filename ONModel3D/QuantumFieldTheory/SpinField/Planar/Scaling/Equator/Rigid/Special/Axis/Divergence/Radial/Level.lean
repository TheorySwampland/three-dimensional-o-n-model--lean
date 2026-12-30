module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Column
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The norm of one transverse component of a closed one-form is the Laplace
transform of the column of its spectrum. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial

open MeasureTheory Set Filter
open Probe (Clock)
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourierKernel)
open scoped Topology InnerProductSpace

private theorem lp_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} (x : Lp ℂ 2 μ) :
    ‖x‖^2 = ∫ a, ‖x a‖^2 ∂μ := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x
  rw [L2.inner_def] at h
  simp only [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,integral_ofReal] at h
  exact (Complex.ofReal_injective h).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {V : Plane → E →L[ℂ] E} {w : Fin 3 → ℝ × Plane → E}
    {σ : Measure EnergyPoint} {P : QFTInfra.Foundation.Point 2 → ℝ}

private theorem square_integrable (hσ : Law P σ) (i : Fin 2) {s : ℝ} (hs : 0 < s) :
    Integrable (fun z : EnergyPoint => z.2 i^2 * Real.exp (-(2*s*z.1))) σ := by
  have h := (hσ.integrable hs).const_mul (2/s^2)
  refine h.mono' ?_ ?_
  · exact (((measurable_momentum i).pow_const 2).mul
      (Real.measurable_exp.comp (measurable_fst.const_mul (2*s)).neg)).aestronglyMeasurable
  filter_upwards [hσ.cone] with z hz
  have h₁ : |z.2 i| ≤ z.1 := hz i
  have h₀ : 0 ≤ z.1 := (abs_nonneg _).trans h₁
  have h₂ : z.2 i^2 ≤ z.1^2 := sq_le_sq' (abs_le.mp h₁).1 (abs_le.mp h₁).2
  have h₃ := Real.pow_div_factorial_le_exp (s*z.1) (by positivity) 2
  have h₄ : z.1^2 ≤ 2/s^2 * Real.exp (s*z.1) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    norm_num [Nat.factorial] at h₃
    nlinarith only [h₃]
  rw [Real.norm_of_nonneg (by positivity)]
  have h₅ : Real.exp (-(2*s*z.1)) = Real.exp (-(s*z.1)) * Real.exp (-(s*z.1)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h₆ : Real.exp (s*z.1) * Real.exp (-(s*z.1)) = 1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  calc
    _ ≤ (2/s^2 * Real.exp (s*z.1)) * Real.exp (-(2*s*z.1)) :=
      mul_le_mul_of_nonneg_right (h₂.trans h₄) (Real.exp_pos _).le
    _ = 2/s^2 * Real.exp (-(s*z.1)) * (Real.exp (s*z.1) * Real.exp (-(s*z.1))) := by rw [h₅]; ring
    _ = _ := by rw [h₆,mul_one]

/-- The Laplace transform of the column. -/
theorem Form.side_laplace (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) (hσ : Law P σ)
    (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E)
    (hJ : ∀ z : Embedding.Site, J (Embedding.packet hσ z) = primitive w (z.1.val,z.2)) (i : Fin 2)
    {s : ℝ} (hs : 0 < s) :
    (∫ z, z.2 i^2 * Real.exp (-(2*s*z.1)) ∂σ) = ‖w i.succ (s,0)‖^2 := by
  let q (h : ℝ) : Embedding.Site := (⟨s,hs⟩,EuclideanSpace.single i h)
  let D (h : ℝ) := Embedding.packet hσ (q h) - Embedding.packet hσ (q 0)
  have h₁ := (hw.primitive_side h hV i (q := (s,0)) hs).tendsto_slope_zero.norm.pow 2
  have h₂ (h : ℝ) : ‖h⁻¹ • (primitive w (s,0+EuclideanSpace.single i (0+h)) -
      primitive w (s,0+EuclideanSpace.single i 0))‖^2 =
        ∫ z : EnergyPoint, (h⁻¹)^2 * (‖Complex.exp (Complex.I * (h*z.2 i : ℝ)) - 1‖^2 * Real.exp (-(2*s*z.1))) ∂σ := by
    have hd : primitive w (s,0+EuclideanSpace.single i (0+h)) - primitive w (s,0+EuclideanSpace.single i 0) =
        J (D h) := by
      rw [map_sub,hJ,hJ,zero_add,zero_add,zero_add]
    rw [hd,norm_smul,LinearIsometry.norm_map,mul_pow,Real.norm_eq_abs,sq_abs,lp_sq,integral_const_mul]
    refine congrArg (_ * ·) (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub (Embedding.packet hσ (q h)) (Embedding.packet hσ (q 0)),
      Embedding.packet_apply hσ (q h),Embedding.packet_apply hσ (q 0)] with z e₁ e₂ e₃
    have hin (h : ℝ) : inner ℝ z.2 (EuclideanSpace.single i h) = h * z.2 i := by
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [e₁,Pi.sub_apply,e₂,e₃]
    simp only [packetEnergyFourierKernel,q,hin,zero_mul,Complex.ofReal_zero,mul_zero,add_zero]
    rw [Complex.exp_add,← mul_sub_one,norm_mul,mul_pow,mul_comm,Complex.norm_exp,Complex.ofReal_re,
      ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  refine tendsto_nhds_unique ?_ h₁
  refine Tendsto.congr (fun h => (h₂ h).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun z => z.2 i^2 * Real.exp (-(2*s*z.1)))
    ?_ ?_ (square_integrable hσ i hs) ?_
  · refine .of_forall fun h => Measurable.aestronglyMeasurable ?_
    have hm := measurable_momentum i
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : h ≠ 0 := hh
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (by positivity),← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hb := Real.norm_exp_I_mul_ofReal_sub_one_le (x := h*z.2 i)
    have hb' := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [Real.norm_eq_abs,sq_abs,mul_pow] at hb'
    refine (mul_le_mul_of_nonneg_left hb' (by positivity)).trans_eq ?_
    field_simp
  · refine .of_forall fun z => ?_
    have hder : HasDerivAt (fun h : ℝ => Complex.exp (Complex.I * (h*z.2 i : ℝ))) (Complex.I * z.2 i) 0 := by
      have h₃ : HasDerivAt (fun h : ℝ => Complex.I * ((h*z.2 i : ℝ) : ℂ)) (Complex.I * z.2 i) 0 := by
        have h₄ := ((hasDerivAt_id (0:ℝ)).mul_const (z.2 i)).ofReal_comp.const_mul Complex.I
        simpa using h₄
      simpa using h₃.cexp
    have h₄ := hder.tendsto_slope_zero.norm.pow 2
    have h₅ : ‖Complex.I * (z.2 i:ℂ)‖^2 = z.2 i^2 := by
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [h₅] at h₄
    refine (h₄.mul_const (Real.exp (-(2*s*z.1)))).congr fun h => ?_
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_assoc]
    simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial
end
