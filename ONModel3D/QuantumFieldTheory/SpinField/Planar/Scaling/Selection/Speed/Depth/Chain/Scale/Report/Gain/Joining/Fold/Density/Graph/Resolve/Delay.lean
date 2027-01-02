module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same one-step delay solves both signed equations. Its norm is bounded by the phase discount, including at the empty period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open Lag.Ordinary (Encodes)
open scoped Topology

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {θ : ℝ} {k : ℕ}

def push (θ : ℝ) : Flow.Seq E →L[ℝ] Flow.Seq E := (2*θ) • Fold.delay

theorem push_zero (θ : ℝ) (z : Flow.Seq E) : push θ z 0 = 0 := smul_zero (2*θ)

theorem push_succ (θ : ℝ) (z : Flow.Seq E) (i : ℕ) : push θ z (i+1) = θ • z i := by
  change (2*θ) • ((1/2:ℝ) • z i) = _
  rw [smul_smul,show (2*θ)*(1/2) = θ by ring]

theorem push_norm (h : θ ∈ Set.Ioo (0:ℝ) 1) :
    ‖push (E := E) θ‖ < 1 := by
  rw [push,norm_smul,Real.norm_of_nonneg (mul_nonneg two_pos.le h.1.le)]
  refine lt_of_le_of_lt ?_ h.2
  exact (mul_le_mul_of_nonneg_left Fold.delay_norm (mul_nonneg two_pos.le h.1.le)).trans_eq
    (by ring)

theorem restart (h : Price θ k) {P : Family ℕ X (Flow.Seq E)} {D : ℕ → Family ℕ X E}
    (hp : Encodes k D P) :
    Move.read (scale h) P = Move.read Fold.inject (D 0) +
      Move.read (push θ) (Move.read (scale h) (Move.read (Fold.advance k) P)) := by
  funext s n
  ext1 x
  refine Flow.Seq.ext fun i => ?_
  change Move.read (scale h) P s n x i = Fold.inject (D 0 s n x) i +
    push θ (Move.read (scale h) (Move.read (Fold.advance k) P) s n x) i
  rw [scale_read h hp]
  cases i with
  | zero =>
    rw [pow_zero,one_smul,push_zero,add_zero]
    rfl
  | succ i =>
    rw [push_succ,scale_read h (hp.advance h.period),smul_smul,pow_succ']
    exact (zero_add _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve
end
