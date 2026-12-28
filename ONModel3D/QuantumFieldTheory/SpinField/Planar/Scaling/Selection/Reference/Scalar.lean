module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Logarithm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Cauchy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning.Trajectory
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The per-cell pressure is a scalar transfer. Its derivative bounds
are independent of the total volume, even when the principal logarithm
of the full partition has no common analytic branch. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open Finset Filter Tuning
open scoped Classical Topology

variable {I E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Gas I} {s : Finset I} {a : V → I → ℝ} {A : E → I → ℂ}
    {w : I → ℝ} {r B N : ℝ}

theorem Gas.scalar (hr : 0 < r) (hn : 0 < N) (hb : 0 ≤ B)
    (hw : ∑ i ∈ s, w i ≤ N * B)
    (h : ∀ z, ‖z‖ ≤ 5*r → G.Small (A z) w s)
    (ha : ∀ i ∈ s, ∀ z, ‖z‖ ≤ 5*r → AnalyticAt ℂ (fun y => A y i) z)
    (J : V →L[ℝ] E) (hj : ‖J‖ ≤ 1)
    (he : ∀ x, ‖x‖ ≤ 5*r → A (J x) = fun i => (a x i : ℂ))
    (g : V →L[ℝ] V) (hg : ∀ x, a (g x) = a x) (hz : a 0 = 0) {x : V} (hx : ‖x‖ ≤ r) :
    ∃ D : V → V →L[ℝ] ℝ,
      Transfer x g (.id ℝ ℝ) (fun y => G.pressure (a y) s / N) D r
        (Cauchy.price r (3/2 * B)) (2*(3/2 * B)/r) := by
  let U := {z : E | ‖z‖ ≤ 5*r}
  obtain ⟨L,hL,hbL,heL,hzL⟩ := Logarithm.branch (U := U) h ha
  let f (z : E) := L z / (N:ℂ)
  have hD : Cauchy.Disk f (5*r) (3/2 * B) := by
    refine ⟨mul_nonneg (by norm_num) hb,fun z h' => ?_,fun z h' => ?_⟩
    · exact (hL z h').div analyticAt_const (Complex.ofReal_ne_zero.mpr hn.ne')
    · unfold f
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,
        div_le_iff₀ hn]
      exact (hbL z h').2.trans ((mul_le_mul_of_nonneg_left hw (by norm_num)).trans_eq (by ring))
  obtain ⟨hu,ht⟩ := Cauchy.regular hr hD J Complex.reCLM hj Complex.reCLM_norm.le
  have hc (v : V) (hv : ‖v‖ ≤ 5*r) : G.pressure (a v) s / N = Complex.reCLM (f (J v)) := by
    have hi := (Cauchy.apply_le J hj v).trans hv
    unfold f
    rw [heL (J v) hi (a v) (he v hv), ← Complex.ofReal_div,Complex.reCLM_apply,Complex.ofReal_re]
  have hzero : G.pressure (a 0) s / N = 0 := by
    have h0 : ‖(0 : V)‖ ≤ 5*r := by rw [norm_zero]; linarith
    have hm : A (J 0) = 0 := by rw [he 0 h0,hz]; ext i; simp
    rw [hc 0 h0, show f (J 0) = 0 by unfold f; rw [hzL _ hm,zero_div], map_zero]
  refine ⟨fun v => Cauchy.compress J Complex.reCLM (fderiv ℂ f (J v)),
    ⟨hu.radius,hu.nonneg,?_,hu.second⟩,hzero,ht x (by linarith),?_,?_⟩
  · intro y hy
    refine (hu.first y hy).congr_of_eventuallyEq ?_
    filter_upwards [continuous_norm.continuousAt.eventually_le_const
      (show ‖y‖ < 5*r by linarith)] with z hz'
    exact hc z hz'
  · exact Eventually.of_forall fun y => by simp [hg]
  · exact Eventually.of_forall fun y => by simp [hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
