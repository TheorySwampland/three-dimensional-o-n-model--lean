module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.JetCost.Rows
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.JetCost.Rows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith


/-! Poisson calibration of the cost and its first two ordinary derivatives, uniformly in the real shift. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Topology ContDiff
open Spectral CostJet

variable {b q C ε : ℝ} {σ : Measure ℝ}

theorem target_regular (hq : 0 < q) (hb : 0 < b) (h : σ ≤ ENNReal.ofReal C • weight q) :
    Continuous (target q b σ) ∧ UniformContinuous (target q b σ) := by
  obtain ⟨B,hB,hh⟩ := ceiling hq hb h
  have hM := regular hq (send h (law hq hb)) hB.le (fun i hi => hh i (by omega))
  have he : target q b σ = dot (output q h (reference q b)) 0 0 := by
    funext s
    rw [target_eq hq hb h,dot,real_inner_self_eq_norm_sq]
    rfl
  rw [he]
  exact ⟨hM.continuous,hM⟩

theorem approx_cost (hq : 0 < q) (hb : 0 < b) (h : σ ≤ ENNReal.ofReal C • weight q)
    (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, (∀ x, g (-x) = g x) ∧ ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      let D := fun s => cost q h g 0 s - target q b σ s
      ∀ s, |D s| ≤ ε ∧ |deriv D s| ≤ ε ∧ |deriv (deriv D) s| ≤ ε ∧
        DifferentiableAt ℝ D s ∧ DifferentiableAt ℝ (deriv D) s := by
  obtain ⟨B,hB,hh⟩ := ceiling hq hb h
  let T := (q+2)^2 * (2*B+1)
  let η := min 1 (ε/T)
  have hp : 0 < T := by unfold T; positivity
  have he : 0 < η := lt_min zero_lt_one (div_pos hε hp)
  obtain ⟨g,hg,hs,hc,hu⟩ := agree hq hb h he
  let X := output q h (input q g)
  let Y := output q h (reference q b)
  have hm : (q+2)^2 * ((2*B+η)*η) ≤ ε := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_right (show η ≤ 1 from min_le_left ..) _) (sq_nonneg _)) he.le).trans ?_
    exact (le_div_iff₀' hp).mp (min_le_right ..)
  have hz : (fun s => cost q h g 0 s - target q b σ s) =
      (fun s => dot X 0 0 s - dot Y 0 0 s) := by
    funext s
    rw [target_eq hq hb h,dot,dot,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    rfl
  refine ⟨g,hg,hs,hc,?_⟩
  rw [hz]
  intro D s
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := second hq (send h (trained hq hs hc)) (send h (law hq hb))
    (by positivity : 0 ≤ (2*B+η)*η) (dot_close hB.le he.le hh hu) s
  exact ⟨h₁.trans hm,h₂.trans hm,h₃.trans hm,h₄,h₅⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
