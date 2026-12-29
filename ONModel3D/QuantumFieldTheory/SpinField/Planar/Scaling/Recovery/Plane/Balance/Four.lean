module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Distance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Four successive reflections control the fidelity of sixteen active factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix

open Optimize (D E F G Shared lift)
open scoped MatrixOrder

private theorem pair_steps {x y z k : ℝ} (hk : 0 ≤ k)
    (h₁ : y^4 ≤ k*x) (h₂ : z^4 ≤ k*y) : z^16 ≤ k^5*x := by
  rw [show (16:ℕ) = 4*4 by decide,pow_mul]
  refine (pow_le_pow_left₀ (by positivity) h₂ 4).trans ?_
  rw [mul_pow,show k^5*x = k^4*(k*x) by ring]
  exact mul_le_mul_of_nonneg_left h₁ (pow_nonneg hk _)

theorem four_steps {w x y z r k : ℝ} (hk : 0 ≤ k) (h₁ : x^4 ≤ k*w)
    (h₂ : y^4 ≤ k*x) (h₃ : z^4 ≤ k*y) (h₄ : r^4 ≤ k*z) : r^256 ≤ k^85*w := by
  rw [show (256:ℕ) = 16*16 by decide,pow_mul]
  refine (pow_le_pow_left₀ (by positivity) (pair_steps hk h₃ h₄) 16).trans ?_
  rw [mul_pow,← pow_mul,show k^85*w = k^(5*16)*(k^5*w) by ring]
  exact mul_le_mul_of_nonneg_left (pair_steps hk h₁ h₂) (pow_nonneg hk _)

variable {I : Type} [Fintype I] [DecidableEq I]
    {P Q : Matrix (G I) (G I) ℝ} {c : ℝ}

def first (P : Matrix (G I) (G I) ℝ) : Matrix I I ℝ :=
  sndTrace (sndTrace (sndTrace (sndTrace P)))

omit [DecidableEq I] in
theorem first_nonneg (h : 0 ≤ P) : 0 ≤ first P :=
  sndTrace_nonneg (sndTrace_nonneg (sndTrace_nonneg (sndTrace_nonneg h)))

omit [DecidableEq I] in
theorem first_trace (P : Matrix (G I) (G I) ℝ) : (first P).trace = P.trace := by
  unfold first
  rw [trace_sndTrace,trace_sndTrace,trace_sndTrace,trace_sndTrace]

structure Four (P : Matrix (G I) (G I) ℝ) (c : ℝ) : Prop where
  full : Expansion P c
  half : Expansion (sndTrace P) c
  quarter : Expansion (sndTrace (sndTrace P)) c
  eighth : Expansion (sndTrace (sndTrace (sndTrace P))) c

theorem Four.shared (h : Four P c) : Shared P (first P) := by
  intro X
  unfold Optimize.insert
  rw [h.full.lift_trace,h.half.lift_trace,h.quarter.lift_trace,h.eighth.lift_trace]
  unfold first
  ring

set_option synthInstance.maxSize 512 in
theorem Four.compare (h : Four P c) (g : Four Q c)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (ht : P.trace = 1) (hu : Q.trace = 1) :
    fidelity (first P) (first Q) ^ 256 ≤ (4*c*c)^85 * fidelity P Q := by
  have hc := h.full.nonneg
  refine four_steps
    (y := fidelity (sndTrace (sndTrace P)) (sndTrace (sndTrace Q)))
    (z := fidelity (sndTrace (sndTrace (sndTrace P))) (sndTrace (sndTrace (sndTrace Q))))
    (by positivity : 0 ≤ 4*c*c)
    (h.full.fourth g.full hp hq ht hu) ?_ ?_ ?_
  · exact h.half.fourth g.half (sndTrace_nonneg hp) (sndTrace_nonneg hq)
      ((trace_sndTrace _).trans ht) ((trace_sndTrace _).trans hu)
  · exact h.quarter.fourth g.quarter (sndTrace_nonneg (sndTrace_nonneg hp))
      (sndTrace_nonneg (sndTrace_nonneg hq))
      (by rw [trace_sndTrace,trace_sndTrace,ht]) (by rw [trace_sndTrace,trace_sndTrace,hu])
  · exact h.eighth.fourth g.eighth (sndTrace_nonneg (sndTrace_nonneg (sndTrace_nonneg hp)))
      (sndTrace_nonneg (sndTrace_nonneg (sndTrace_nonneg hq)))
      (by rw [trace_sndTrace,trace_sndTrace,trace_sndTrace,ht])
      (by rw [trace_sndTrace,trace_sndTrace,trace_sndTrace,hu])

set_option synthInstance.maxSize 512 in
theorem Four.lower (h : Four P c) (g : Four Q c)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (ht : P.trace = 1) (hu : Q.trace = 1)
    (hd : nuclear (first P - first Q) ≤ 1/2) :
    (3/4 : ℝ) ^ 256 ≤ (4*c*c)^85 * fidelity P Q := by
  have hf := fidelity_lower (first_nonneg hp) (first_nonneg hq)
    ((first_trace _).trans ht) ((first_trace _).trans hu)
  have hl : 3/4 ≤ fidelity (first P) (first Q) := by linarith only [hd,hf]
  exact (pow_le_pow_left₀ (by norm_num) hl 256).trans (h.compare g hp hq ht hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
