module

public import ONModel3D.StatisticalMechanics.Lateral.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fixed-section buffers for os/vector/surface.md, lines 78–88.
Subtracting the common pressure at length 2m reduces the two end
factors and the normalization to three fixed pressure increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open Filter Prism
open scoped Topology

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (A : Transfer X)

def buffer (i j n : ℕ) : ℝ :=
  Real.exp (speed A)^n * Real.sqrt (A.partition (2*i)) * Real.sqrt (A.partition (2*j)) /
    A.partition (i+n+j)

theorem buffer_pos (i j n : ℕ) : 0 < buffer A i j n :=
  div_pos (mul_pos (mul_pos (pow_pos (Real.exp_pos _) _) (Real.sqrt_pos.mpr (A.partition_pos _)))
    (Real.sqrt_pos.mpr (A.partition_pos _))) (A.partition_pos _)

theorem log_buffer (i j n : ℕ) :
    Real.log (buffer A i j n) = n * speed A + A.pressure (2*i) / 2 +
      A.pressure (2*j) / 2 - A.pressure (i+n+j) := by
  have hn := pow_pos (Real.exp_pos (speed A)) n
  have hi := Real.sqrt_pos.mpr (A.partition_pos (2*i))
  have hj := Real.sqrt_pos.mpr (A.partition_pos (2*j))
  rw [buffer, Real.log_div (mul_pos (mul_pos hn hi) hj).ne' (A.partition_pos _).ne',
    Real.log_mul (mul_pos hn hi).ne' hj.ne', Real.log_mul hn.ne' hi.ne',
    Real.log_pow, Real.log_exp, Real.log_sqrt (A.partition_pos _).le,
    Real.log_sqrt (A.partition_pos _).le]
  rfl

theorem tendsto_log_buffer (a b n : ℕ) :
    Tendsto (fun m => Real.log (buffer A (m+a) (m+b) n)) atTop (𝓝 0) := by
  have h := ((((tendsto_pressure_gap A (2*a)).div_const 2).const_add (n * speed A)).add
    ((tendsto_pressure_gap A (2*b)).div_const 2)).sub (tendsto_pressure_gap A (a+n+b))
  have he : n * speed A + ((2*a : ℕ) : ℝ) * speed A / 2 +
      ((2*b : ℕ) : ℝ) * speed A / 2 - ((a+n+b : ℕ) : ℝ) * speed A = 0 := by
    push_cast
    ring
  rw [he] at h
  refine h.congr fun m => ?_
  rw [log_buffer, show 2*(m+a) = 2*m+2*a by omega, show 2*(m+b) = 2*m+2*b by omega,
    show m+a+n+(m+b) = 2*m+(a+n+b) by omega]
  ring

theorem tendsto_buffer (a b n : ℕ) :
    Tendsto (fun m => buffer A (m+a) (m+b) n) atTop (𝓝 1) := by
  simpa only [Real.exp_log (buffer_pos A _ _ _), Real.exp_zero] using
    (tendsto_log_buffer A a b n).rexp

theorem buffer_le_exp (i j n : ℕ) {C : ℝ}
    (h : ∀ k, A.pressure 0 + k * speed A - C ≤ A.pressure k) :
    buffer A i j n ≤ Real.exp C := by
  rw [← Real.log_le_iff_le_exp (buffer_pos A i j n), log_buffer]
  have hi := pressure_le_speed A (2*i)
  have hj := pressure_le_speed A (2*j)
  have hn := h (i+n+j)
  push_cast at hi hj hn
  linarith only [hi, hj, hn]

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
end
