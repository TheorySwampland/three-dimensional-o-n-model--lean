module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Smooth
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Frequency windows obtained from Schwartz functions on the
physical energy line. The Euler derivative preserves this class, and
the quotient by the cubic discount extends continuously through the
infinite-energy endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Rigid.Cubic Filter Set
open scoped Topology SchwartzMap ContDiff

def euler (f : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (fun x : ℝ => x) (SchwartzMap.derivCLM ℝ ℝ f)

theorem log_deriv (f : 𝓢(ℝ, ℝ)) :
    deriv (fun s => f (Real.exp s)) = fun s => euler f (Real.exp s) := by
  funext s
  have h := ((f.hasDerivAt (Real.exp s)).comp s (Real.hasDerivAt_exp s)).deriv
  rw [euler, SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id',
    SchwartzMap.derivCLM_apply, smul_eq_mul, mul_comm]
  exact h

theorem log_decay (f : 𝓢(ℝ, ℝ)) : Decays (fun s => f (Real.exp s)) := by
  let w := fun x : ℝ => (1 + x)^3
  have hw : Function.HasTemperateGrowth w := by unfold w; fun_prop
  let F : 𝓢(ℝ, ℝ) := SchwartzMap.smulLeftCLM ℝ w f
  let H := fun u => F (-Real.log u) / Real.Gamma 3
  let g := Function.update H 0 0
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro u
    by_cases hu : u = 0
    · subst u
      rw [continuousAt_update_same]
      have ht : Tendsto (fun u => -Real.log u) (𝓝[≠] 0) atTop :=
        tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsNE_zero
      simpa only [H, Function.comp_def, zero_div] using
        ((F.tendsto_cocompact.mono_left atTop_le_cocompact).comp ht).div_const (Real.Gamma 3)
    rw [continuousAt_update_of_ne hu]
    exact (F.continuous.continuousAt.comp (Real.continuousAt_log hu).neg).div_const _
  refine ⟨g, hg.continuousOn, fun x hx => ?_⟩
  have hp : 0 < Real.Gamma 3 := Real.Gamma_pos_of_pos (by norm_num)
  have hn : coordinate x ≠ 0 := (Real.exp_pos _).ne'
  change f (Real.exp (Real.log x)) = _
  rw [Real.exp_log hx, show g (coordinate x) = H (coordinate x) from Function.update_of_ne hn _ _]
  dsimp only [H, coordinate, F, discount]
  rw [max_eq_left hx.le, Real.log_exp, neg_neg, SchwartzMap.smulLeftCLM_apply_apply hw,
    smul_eq_mul]
  unfold w
  field_simp

theorem smooth_window (f : 𝓢(ℝ, ℝ)) (hp : ∀ x : ℝ, 0 < x → 0 < f x) :
    SmoothWindow (fun s => f (Real.exp s)) := by
  refine ⟨fun _ => hp _ (Real.exp_pos _), (f.smooth ⊤).comp Real.contDiff_exp, log_decay f, ?_, ?_⟩
  · rw [log_deriv]
    exact log_decay _
  rw [log_deriv, log_deriv]
  exact log_decay _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
