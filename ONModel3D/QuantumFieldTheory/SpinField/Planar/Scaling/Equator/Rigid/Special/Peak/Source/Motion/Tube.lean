module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The moving pole stays outside a neighborhood of the contact
diagonal. The localized velocity has a Lipschitz bound there,
uniform even at zero regularization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

open scoped ContDiff

def speedTest (n ρ : ℝ) (q z : Point 2) (u : ℝ) := Cap.window n q * velocity ρ q z u

abbrev Parameters := (Point 2 × Point 2) × (ℝ × ℝ)

def speedAt (n : ℝ) (v : Parameters) := speedTest n v.2.2 v.1.1 v.1.2 v.2.1

theorem quadratic_norm (q : Point 2) : quadratic q ≤ ‖q‖ ^ 2 := by
  have h := pow_le_pow_left₀ (show 0 ≤ radius q from Real.sqrt_nonneg _)
    (Collision.Ring.radius_le_two_norm q) 2
  rw [quadratic]
  linarith only [h]

theorem near_denominator {q z : Point 2} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hz : dist q z ≤ 1/2) : 0 < denominator q z u := by
  have h₁ : quadratic (q - z) ≤ 1/4 := by
    rw [dist_eq_norm] at hz
    exact (quadratic_norm _).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_eq (by norm_num))
  have h₂ : -(1/4) ≤ (q ⬝ᵥ z) / 2 := by
    rw [quadratic_sub] at h₁
    linarith only [h₁, quadratic_nonneg q, quadratic_nonneg z]
  have h₃ := mul_le_mul_of_nonneg_left h₂ hu.1
  have h₄ := mul_nonneg (mul_nonneg (sq_nonneg u) (quadratic_nonneg q)) (quadratic_nonneg z)
  unfold denominator
  linarith only [h₃, h₄, hu.2]

theorem speed_smooth (n : ℝ) {v : Parameters}
    (hl : 0 < localTerm v.2.2 v.1.1 v.2.1)
    (hm : 0 < mixedTerm v.2.2 v.1.1 v.1.2 v.2.1) : ContDiffAt ℝ ∞ (speedAt n) v := by
  have hw : ContDiff ℝ ∞ (fun p : Parameters => Cap.window n p.1.1) :=
    (Cap.window_smooth n).comp (contDiff_fst.comp contDiff_fst)
  refine hw.contDiffAt.mul (ContDiffAt.sub (ContDiffAt.div ?_ ?_ hl.ne')
    (ContDiffAt.div ?_ ?_ hm.ne'))
  all_goals
    simp only [localTerm, mixedTerm, rate, denominator, quadratic_dot, dotProduct]
    fun_prop

def tube (R : ℝ) : Set Parameters :=
  ((Metric.closedBall (0 : Point 2) R ×ˢ Metric.closedBall (0 : Point 2) R) ×ˢ
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ∩ {p | dist p.1.1 p.1.2 ≤ 1/2}

theorem tube_compact (R : ℝ) : IsCompact (tube R) :=
  (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod
    (isCompact_Icc.prod isCompact_Icc)).inter_right
      (isClosed_le ((continuous_fst.comp continuous_fst).dist (continuous_snd.comp continuous_fst))
        continuous_const)

theorem speed_lipschitz (n R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ tube R, |speedAt n p| ≤ K ∧
      ∀ y ∈ tube R, |speedAt n p - speedAt n y| ≤ K * dist p y := by
  have hl : LocallyLipschitzOn (tube R) (speedAt n) := by
    intro p hp
    have hr := hp.1.2.2.1
    have ht := localTerm_pos hr p.1.1 p.2.1
    have hq := quadratic_nonneg p.1.1
    have hz := quadratic_nonneg p.1.2
    have hm : 0 < mixedTerm p.2.2 p.1.1 p.1.2 p.2.1 :=
      add_pos_of_pos_of_nonneg (near_denominator hp.1.2.1 hp.2) (by positivity)
    obtain ⟨K, s, hs, hk⟩ := ((speed_smooth n (v := p) ht hm).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨K, s, mem_nhdsWithin_of_mem_nhds hs, hk⟩
  obtain ⟨C, hc⟩ := hl.exists_lipschitzOnWith_of_compact (tube_compact R)
  obtain ⟨B, hb⟩ := (tube_compact R).exists_bound_of_continuousOn hl.continuousOn
  refine ⟨max B C, C.coe_nonneg.trans (le_max_right ..), fun p hp => ⟨?_, ?_⟩⟩
  · rw [← Real.norm_eq_abs]
    exact (hb p hp).trans (le_max_left ..)
  · intro y hy
    rw [← Real.dist_eq]
    exact (hc.dist_le_mul p hp y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
