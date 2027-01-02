module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Prepare.Projection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A compactly supported weighted average of uniformly approximable vectors has the same operator budget, with at most twice the error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Prepare

open Real (exp)
open Set
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B N : VonNeumannAlgebra H} {Ω x y z : H} {X Y : H →L[ℂ] H}
    {A C R R' ε ε' k K t : ℝ}

attribute [local instance] InnerProductSpace.complexToReal
variable {v p : H}

open MeasureTheory
variable {f : ℝ → H} {φ : ℝ → ℂ}
local notation "I" => Icc (-K) K

theorem mean_bound (hf : Continuous f) (hφ : Continuous φ)
    (hm : (∫ t in I, ‖φ t‖) ≤ 1) (hC : 0 ≤ C)
    (he : ∀ t ∈ I, ‖⟪v,f t⟫_ℂ‖ ≤ C) :
    ‖⟪v,∫ t in I, φ t • f t⟫_ℂ‖ ≤ C := by
  have hi : IntegrableOn (fun t => φ t • f t) I := (hφ.smul hf).integrableOn_Icc
  have hj : IntegrableOn (fun t => ‖φ t‖) I := hφ.norm.integrableOn_Icc
  change ‖(innerSL ℂ v) (∫ t in I, φ t • f t)‖ ≤ C
  rw [← ContinuousLinearMap.integral_comp_comm _ hi]
  refine le_trans ?_ (mul_le_of_le_one_left hC hm)
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hj.mul_const C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change ‖⟪v,φ t • f t⟫_ℂ‖ ≤ ‖φ t‖ * C
  rw [inner_smul_right,norm_mul]
  exact mul_le_mul_of_nonneg_left (he t ht) (norm_nonneg _)

theorem residual (hf : Continuous f) (hφ : Continuous φ)
    (hm : (∫ t in I, ‖φ t‖) ≤ 1) (hε : 0 ≤ ε)
    (he : ∀ t ∈ I, Admits B Ω (f t) R ε)
    (hy : y = ∫ t in I, φ t • f t)
    (hp : 0 ≤ ⟪y-p,p⟫_ℝ)
    (hh : ∀ w ∈ reached B Ω R, ⟪y-p,w⟫_ℝ ≤ ⟪y-p,p⟫_ℝ) :
    ‖y-p‖ ≤ ε := by
  by_cases hz : y-p = 0
  · rwa [hz,norm_zero]
  have hv : ‖⟪y-p,y⟫_ℂ‖ ≤ ⟪y-p,p⟫_ℝ + ‖y-p‖ * ε := by
    have he' := mean_bound hf hφ hm (add_nonneg hp (mul_nonneg (norm_nonneg _) hε))
      fun t ht => support hh (he t ht)
    rwa [← hy] at he'
  have hr : ⟪y-p,y⟫_ℝ ≤ ⟪y-p,p⟫_ℝ + ‖y-p‖ * ε :=
    (Complex.re_le_norm ⟪y-p,y⟫_ℂ).trans hv
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  rw [← sq,← real_inner_self_eq_norm_sq,inner_sub_right]
  linarith only [hr]

theorem mean (hf : Continuous f) (hφ : Continuous φ)
    (hm : (∫ t in I, ‖φ t‖) ≤ 1) (hR : 0 ≤ R) (hε : 0 < ε)
    (he : ∀ t ∈ I, Admits B Ω (f t) R ε) :
    Admits B Ω (∫ t in I, φ t • f t) R (ε+ε) := by
  let y := ∫ t in I, φ t • f t
  obtain ⟨p,hp,hi,hh⟩ := project B Ω y hR
  have hl := residual hf hφ hm hε.le he (show y = _ from rfl) hi hh
  obtain ⟨_,⟨Y,hY,hn,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp hp _ hε
  rw [dist_eq_norm] at hy
  exact ⟨Y,hY,hn,(norm_sub_le_norm_sub_add_norm_sub y p _).trans (add_le_add hl hy.le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Prepare
end
