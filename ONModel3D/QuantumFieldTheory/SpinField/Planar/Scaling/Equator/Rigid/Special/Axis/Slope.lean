module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Maximum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strict
import Mathlib.Tactic.Linarith

/-! The supporting slopes act on the normalized two-point profile
with no dilation hypothesis on the law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open Critical Collision NonGaussian Orbit Real Filter

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P : FieldLaw 2} {η : ℝ}

theorem slope (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hP : P ∈ clusterLaws ν S p) :
    ∃ M : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ s q : ℝ, |q| ≤ M ∧ ∀ u : ℝ,
        line (timeAct p s P) (exp u) ≤ line (timeAct p s P) 1 * exp (-q*u + ε*u^2) := by
  have h := hg.strict hν hS hp hP
  obtain ⟨_,C,_,hC,hb⟩ := h.growth
  let f := fun s => log (line P (exp s))
  have hf : Continuous f :=
    ((continuous_line hν hS hp hP).comp_continuous continuous_exp
      (fun t => exp_pos t)).log fun s => (h.positive _ (exp_pos s)).ne'
  have hu : ∀ s, f s - f 0 ≤ |log C| + 2 * |s| := by
    intro s
    simp only [f,exp_zero]
    rcases le_total 0 s with hs | hs
    · have hle := (line_order hν hS hp hP one_pos (one_le_exp_iff.mpr hs)).2
      exact (sub_nonpos.mpr (log_le_log (h.positive _ (exp_pos s)) hle)).trans (by positivity)
    have hle := (hb _ 1 (exp_pos s) (exp_le_one_iff.mpr hs)).2
    have hl := log_le_log (h.positive _ (exp_pos s)) hle
    have ht := h.positive 1 one_pos
    rw [one_div,log_mul (by positivity) ht.ne',log_mul hC.ne' (by positivity),
      log_rpow (by positivity),log_inv,log_exp] at hl
    rw [abs_of_nonpos hs]
    linarith only [hl,le_abs_self (log C),hs,mul_nonpos_of_nonneg_of_nonpos h.gap.le hs]
  refine ⟨2 * (|log C|+3),fun ε he he' => ?_⟩
  obtain ⟨s,q,hq,hh⟩ := maximum hf (abs_nonneg _) hu he he'
  refine ⟨s,q,hq,fun u => ?_⟩
  have h₁ := exp_le_exp.mpr (hh u)
  rw [exp_sub,show f (s+u) = log (line P (exp (s+u))) from rfl,
    show f s = log (line P (exp s)) from rfl,exp_log (h.positive _ (exp_pos _)),
    exp_log (h.positive _ (exp_pos _))] at h₁
  have h₂ := (div_le_iff₀ (h.positive _ (exp_pos s))).mp h₁
  have h₃ := line_timeAct hν hS hp hP s one_pos
  rw [mul_one] at h₃
  rw [exp_add,line_timeAct hν hS hp hP s (exp_pos u),h₃,mul_comm (exp _),
    mul_assoc] at h₂
  exact le_of_mul_le_mul_left h₂ (pow_pos (gain_pos hp (cluster_unit hν hS hp hP).1 _) 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
