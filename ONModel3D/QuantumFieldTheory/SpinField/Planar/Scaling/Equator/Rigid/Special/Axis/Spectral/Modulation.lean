module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Action.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane.Wave
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Strong continuity and the generator of frequency modulation -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

open Filter Plane
open scoped Topology

open scoped Classical in
noncomputable def momentum (q : ℝ) (X : H q) : H q :=
  if h : MemLp (fun x : ℝ => (x:ℂ)*X x) 2 (weight q) then h.toLp _ else 0

theorem momentum_apply (X : H q) (hm : MemLp (fun x : ℝ => (x:ℂ)*X x) 2 (weight q)) :
    ⇑(momentum q X) =ᵐ[weight q] fun x => (x:ℂ)*X x := by
  rw [momentum,dite_eq_left hm]
  exact hm.coeFn_toLp

private noncomputable def osc (X : H q) (x t : ℝ) :=
  Complex.exp (Complex.I*(t:ℂ)*x) * X x

private theorem osc_norm (X : H q) (x t : ℝ) : ‖osc X x t‖ = ‖X x‖ := by
  simp [osc,Complex.norm_exp]

private theorem osc_deriv (X : H q) (x : ℝ) :
    HasDerivAt (osc X x) (Complex.I * ((x:ℂ)*X x)) 0 := by
  unfold osc
  simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul,mul_one,mul_assoc]
    using! ((((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).const_mul Complex.I).mul_const
      (x:ℂ)).cexp.mul_const (X x))

private theorem osc_slope (X : H q) (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ‖slope (osc X x) 0 t‖ ≤ ‖(x:ℂ)*X x‖ := by
  rw [slope_def_module,norm_smul,norm_inv,mul_comm,← div_eq_mul_inv,sub_zero,
    div_le_iff₀ (norm_pos_iff.mpr ht)]
  unfold osc
  rw [Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,← sub_mul,norm_mul,norm_mul,
    Complex.norm_real,mul_comm _ ‖t‖,← mul_assoc,mul_assoc Complex.I,← Complex.ofReal_mul]
  exact mul_le_mul_of_nonneg_right
    (Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (norm_mul _ _)) (norm_nonneg _)

theorem phase_limit (X : H q) :
    Tendsto (fun t : ℝ => phase q t X) (𝓝 0) (𝓝 X) := by
  refine Plane.tendsto (f := fun t x => osc X x t)
    (.of_forall fun t => phase_apply q t X) Filter.EventuallyEq.rfl
    (((Lp.memLp X).norm.const_mul 2).integrable_sq) ?_ ?_
  · exact .of_forall fun t => .of_forall fun x => pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le ..).trans_eq (by rw [osc_norm,two_mul])) _
  refine .of_forall fun x => ?_
  have he : osc X x 0 = X x := by simp [osc]
  exact he ▸ (osc_deriv X x).continuousAt.tendsto

theorem phase_deriv (X : H q) (hm : MemLp (fun x : ℝ => (x:ℂ)*X x) 2 (weight q)) :
    HasDerivAt (fun t : ℝ => phase q t X) (Complex.I • momentum q X) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine Plane.tendsto (f := fun t x => slope (osc X x) 0 t)
    (g := fun x => Complex.I * ((x:ℂ)*X x)) ?_ ?_ ((hm.norm.const_mul 2).integrable_sq) ?_
    (.of_forall fun x => (osc_deriv X x).tendsto_slope)
  · filter_upwards with t
    rw [slope_def_module]
    have he := (Lp.coeFn_sub ..).trans ((phase_apply q t X).sub (phase_apply q 0 X))
    filter_upwards [Lp.coeFn_smul (t-0)⁻¹ (phase q t X - phase q 0 X),he] with x hx hy
    rw [hx,Pi.smul_apply,hy,Pi.sub_apply]
    exact (slope_def_module (osc X x) 0 t).symm
  · filter_upwards [Lp.coeFn_smul Complex.I (momentum q X),momentum_apply X hm] with x hx hy
    rw [hx,Pi.smul_apply,hy,smul_eq_mul]
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine .of_forall fun x => pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans ?_) _
  rw [norm_mul,Complex.norm_I,one_mul,two_mul]
  exact add_le_add (osc_slope X x ht) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
