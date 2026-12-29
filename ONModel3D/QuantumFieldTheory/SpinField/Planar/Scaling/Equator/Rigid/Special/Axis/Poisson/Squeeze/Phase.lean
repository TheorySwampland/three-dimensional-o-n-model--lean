module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Operations
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Box
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Dilation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-! A fixed phase after rescaling the integration variable in the transform. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Topology ContDiff
open Real

namespace Squeeze

noncomputable def price (F : Row) (p : Plane) : ℂ := transform (fun x => F (p.1,x)) (exp p.2)

noncomputable def integrand (F : Row) (p : Plane) (x : ℝ) : ℂ :=
  Complex.ofReal (exp (-p.2) * F (p.1,exp (-p.2)*x)) * Complex.exp (Complex.I * (x:ℂ))

variable {δ L a s : ℝ} {F : Row}

theorem price_integral (F : Row) (p : Plane) : price F p = ∫ x, integrand F p x :=
  Tail.integral_scale _ _

namespace Box

theorem support (h : Box δ L F) {p : Plane} (ha : |p.1| < δ) {x : ℝ}
    (hx : exp p.2 * L < |x|) : integrand F p x = 0 := by
  have hu : L < |exp (-p.2)*x| := by
    rw [abs_mul,abs_of_pos (exp_pos _),exp_neg,← div_eq_inv_mul,lt_div_iff₀ (exp_pos _),mul_comm]
    exact hx
  simp [integrand,h.away (p.1,exp (-p.2)*x) ha hu]

theorem regular_integrand (h : Box δ L F) {z : Plane × ℝ} (ha : |z.1.1| < δ) :
    ContDiffAt ℝ ∞ (Function.uncurry (integrand F)) z := by
  let P := fun w : Plane × ℝ => (w.1.1,exp (-w.1.2)*w.2)
  have hf : ContDiffAt ℝ ∞ (F ∘ P) z :=
    (h.regular (P z) ha).comp z (by unfold P; fun_prop)
  change ContDiffAt ℝ ∞ (fun w : Plane × ℝ =>
    Complex.ofReal (exp (-w.1.2) * (F ∘ P) w) * Complex.exp (Complex.I * (w.2:ℂ))) z
  have hs : ContDiffAt ℝ ∞ (fun w : Plane × ℝ => exp (-w.1.2) * (F ∘ P) w) z := by
    exact ContDiffAt.mul (by fun_prop) hf
  have he : ContDiffAt ℝ ∞ (fun w : Plane × ℝ => Complex.exp (Complex.I * (w.2:ℂ))) z := by
    have hm : ContDiffAt ℝ ∞ (fun w : Plane × ℝ => (w.2:ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z contDiffAt_snd
    exact (contDiffAt_const.mul hm).cexp
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hs).mul he

theorem integrand_dir (h : Box δ L F) {p : Plane} (ha : |p.1| < δ) (x : ℝ) :
    fderiv ℝ (fun v => integrand F v x) p (1,0) = integrand (axis F) p x ∧
    fderiv ℝ (fun v => integrand F v x) p (0,1) = integrand (flow F) p x := by
  have hf : DifferentiableAt ℝ (fun v => integrand F v x) p :=
    ((h.regular_integrand (z := (p,x)) ha).comp p
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  rcases p with ⟨a,s⟩
  have hu : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-s)) s := by
    simpa using (hasDerivAt_id' s).neg.exp
  have h₁ : HasDerivAt (fun t => (t,s)) (1,0) a := by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const s a)).hasDerivAt
  have h₂ : HasDerivAt (fun t => (a,t)) (0,1) s := by
    simpa using ((hasFDerivAt_const (𝕜 := ℝ) a s).prodMk (hasFDerivAt_id s)).hasDerivAt
  constructor
  · exact (hf.hasFDerivAt.comp_hasDerivAt a h₁).unique
      (((h.first ha (exp (-s)*x)).const_mul (exp (-s))).ofReal_comp.mul_const _)
  · have hv := (h.second ha (exp (-s)*x)).comp s (hu.mul_const x)
    refine (hf.hasFDerivAt.comp_hasDerivAt s h₂).unique ?_
    refine ((hu.fun_mul hv).ofReal_comp.mul_const (Complex.exp (Complex.I * (x:ℂ)))).congr_deriv ?_
    simp only [integrand,flow,Function.comp_apply]
    congr 2
    ring

end Box
end Squeeze

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
