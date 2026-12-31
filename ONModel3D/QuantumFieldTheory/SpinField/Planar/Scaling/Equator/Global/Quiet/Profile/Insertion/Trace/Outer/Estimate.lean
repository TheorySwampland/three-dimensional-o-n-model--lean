module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Outer.Remote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single choice of constants controls the outer flux for
every primitive rate at most one half. At the reciprocal outer
radius the fee is exponentially small. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real MeasureTheory Stress.Fixed Set
open Window.Ramp.Budget.Plan.Scale (State)
open Selection.Observation.Estimate
open Discrete (Raw vector)
open Selection.Speed (spacing)

variable {ν : State} {K C S : ℝ}

theorem outer_estimate (hν : IsFreeBoundaryState betaChi ν) (B : ℝ) (hK : 0 < K)
    (hC : 0 < C) (hS : 0 < S) :
    ∃ b t D : ℝ, 128 ≤ b ∧ 0 ≤ t ∧ 0 < D ∧
    ∀ {F : Frame} {U : Raw} {n : ℕ} {s v y M c r a P α : ℝ},
      F.ν = ν → t ≤ F.t → |s| ≤ B → |v| ≤ 1 → b ≤ exp y → α ≤ 1/2 →
      y ≤ c*M → r ∈ Icc (0:ℝ) (1/2) → a ∈ Icc (0:ℝ) S →
      Construction.Mesh.Local F.ν U n P → F.V = vector (spacing F.t) U →
      Located F.ν U F.t 1 K → Ward.price₃ U (log (exp y/64)+F.t) ≤ K →
      Primitive F.ν F.V (exp F.t) M c C r a F.A →
      |F.traceRatio (F.tracePoint s v) (F.flux (exp y))| ≤ D * exp (-(α*y)) := by
  obtain ⟨b,t,D,hb,ht,hD,ho⟩ := outer_flux hν B
  refine ⟨b,t,D*(64^3*K+64^3*(C*S)),hb,ht,by positivity,?_⟩
  intro F U n s v y M c r a P α hF ht' hs hv hL hα hm hr ha hu hV hl hp h
  have h₁ : 64 ≤ exp y := by linarith only [hb,hL]
  have hy : 0 ≤ y := one_le_exp_iff.mp (by linarith only [h₁])
  have h₂ : exp y/64 ∈ Icc (exp (-(c*M))) (exp (c*M)) :=
    ⟨(exp_le_one_iff.mpr (by linarith only [hy,hm])).trans (by linarith only [h₁]),
      (div_le_self (exp_pos y).le (by norm_num)).trans (exp_le_exp.mpr hm)⟩
  have h₃ : C*a*(exp y/64)^r ≤ C*S*exp (y/2) := by
    have h₀ := ha.1
    refine mul_le_mul (mul_le_mul_of_nonneg_left ha.2 hC.le) ?_ (by positivity) (by positivity)
    refine (rpow_le_rpow (by positivity : 0 ≤ exp y/64)
      (div_le_self (exp_pos y).le (by norm_num)) hr.1).trans ?_
    rw [rpow_def_of_pos (exp_pos _),log_exp,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hr.2 hy]
  obtain ⟨he,hw⟩ := outer_entries (by rwa [hF]) hu hl h₁ hp h h₂ hr.1 h₃
  refine (ho hF ht' hs hv hL hu.traceless hV he hw).trans ?_
  have h₄ : exp (y/2) / exp y ≤ exp (-(α*y)) := by
    rw [← exp_sub,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hα hy]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₄ (by positivity))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by
    linarith only [mul_le_mul_of_nonneg_left (one_le_exp (div_nonneg hy zero_le_two))
      (show 0 ≤ D*K by positivity)]) (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
