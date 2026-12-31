module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target.Equation
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The charge at a root may depend on the point of the complex
ball. Fix the ordering of the scalar objects, so the logarithm is
analytic even with these varying majorants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

variable {I E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Gas I} {s : Finset I} {a : V → I → ℝ} {A : E → I → ℂ}
    {r B C L : ℝ} {n : ℕ} {g : V →L[ℝ] V}

theorem scalar (hr : 0 < r) (hn : 0 < n) (hb : 0 ≤ B)
    (h : ∀ z, ‖z‖ ≤ 5*r → ∃ w, G.Small (A z) w s ∧ ∑ i ∈ s, w i ≤ n*B)
    (ha : ∀ i ∈ s, ∀ z, ‖z‖ ≤ 5*r → AnalyticAt ℂ (fun y => A y i) z)
    (J : V →L[ℝ] E) (hj : ‖J‖ ≤ 1)
    (he : ∀ x, ‖x‖ ≤ 5*r → A (J x) = fun i => (a x i : ℂ))
    (hg : ∀ x, a (g x) = a x) (hz : a 0 = 0)
    (hc : Cauchy.price r (3/2 * B) ≤ C) (hl : 2*(3/2 * B)/r ≤ L)
    {x : V} (hx : ‖x‖ ≤ r) :
    ∃ D, Transfer x g (.id ℝ ℝ) (fun y => G.pressure (a y) s / n) D r C L := by
  obtain ⟨rank,hk⟩ := Logarithm.enumerate s
  let f := fun z => Logarithm.value G rank (A z) s / (n:ℂ)
  have hn' : 0 < (n:ℝ) := by positivity
  have hd : Cauchy.Disk f (5*r) (3/2 * B) := by
    refine ⟨by positivity,fun z h' => ?_,fun z h' => ?_⟩
    · obtain ⟨w,hw,_⟩ := h z h'
      exact (Logarithm.analytic (a := A) rank hw (fun i hi => ha i hi z h')).div
        analyticAt_const (by exact_mod_cast hn.ne')
    obtain ⟨w,hw,ht⟩ := h z h'
    unfold f
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ hn']
    exact (Logarithm.bound rank hw).trans
      ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq (by ring))
  have hv (v : V) (h' : ‖v‖ ≤ 5*r) :
      G.pressure (a v) s / n = Complex.reCLM (f (J v)) := by
    obtain ⟨w,hw,_⟩ := h (J v) ((Cauchy.apply_le J hj v).trans h')
    have hw' : G.Small (a v) w s := hw.mono (fun i _ => by rw [he v h']; simp)
    unfold f
    rw [he v h',Logarithm.agreement hk hw',← Complex.ofReal_natCast,← Complex.ofReal_div,
      Complex.reCLM_apply,Complex.ofReal_re]
  obtain ⟨hu,ht⟩ := Cauchy.regular hr hd J Complex.reCLM hj Complex.reCLM_norm.le
  let D := fun v => Cauchy.compress J Complex.reCLM (fderiv ℂ f (J v))
  have hu' : Regular (fun y => G.pressure (a y) s / n) D r (Cauchy.price r (3/2 * B)) := by
    refine ⟨hu.radius,hu.nonneg,?_,hu.second⟩
    intro y hy
    refine (hu.first y hy).congr_of_eventuallyEq ?_
    filter_upwards [continuous_norm.continuousAt.eventually_le_const
      (show ‖y‖ < 5*r by linarith)] with z hz'
    exact hv z hz'
  refine ⟨D,Target.increase hu' hc,?_,(ht _ (by linarith)).trans hl,
    .of_forall fun y => by simp [hg],.of_forall fun y => by simp [hg]⟩
  have h0 : ‖(0 : V)‖ ≤ 5*r := by rw [norm_zero]; positivity
  rw [hv 0 h0]
  unfold f
  rw [he 0 h0,hz]
  simp [Logarithm.at_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
