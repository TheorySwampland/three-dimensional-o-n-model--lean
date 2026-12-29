module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Power.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Trace

/-! # Dyadic powers of the trace of a marked matrix product -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix
open scoped ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Repeated Hilbert–Schmidt estimates retain one Gram moment and (2r-1)
unmarked moments for a dyadic exponent (r). -/
theorem trace_dyadic (A B : Matrix I I ℂ) (hA : A.IsHermitian) (j : ℕ) :
    let r : ℕ := 2^j
    ‖(B*A^(2*r-1)).trace‖^(2*r) ≤ ((Bᴴ*B)^r).trace.re * (A^(2*r)).trace.re^(2*r-1) := by
  induction j generalizing A B with
  | zero =>
    simpa using trace_mul_pow_step A B hA 0 1
  | succ j ih =>
    let r : ℕ := 2^j
    let m := 2*r
    have hr : 0 < r := pow_pos (by decide) _
    have hm : 0 < m := Nat.mul_pos (by decide) hr
    have hdouble : 2^j.succ = m := by rw [pow_succ, Nat.mul_comm]
    dsimp only
    rw [hdouble]
    let z : ℂ := (B*A^(2*m-1)).trace
    let u : ℂ := (Bᴴ*B*A^(2*m-2)).trace
    let T : ℝ := (A^(2*m)).trace.re
    let G : ℝ := ((Bᴴ*B)^m).trace.re
    have hfirst : m-1+m = 2*m-1 := by omega
    have hsecond : m-1+(m-1) = 2*m-2 := by omega
    have hthird : m+m = 2*m := by omega
    have hstep : ‖z‖^2 ≤ u.re*T := by
      simpa only [z, u, T, hfirst, hsecond, hthird] using trace_mul_pow_step A B hA (m-1) m
    have hu : 0 ≤ u.re := by
      have h := trace_gram_nonneg (B*A^(m-1))
      rw [trace_mul_pow_gram A B hA, hsecond] at h
      exact h
    have hT : 0 ≤ T := by
      have h := trace_gram_nonneg (A^m)
      rw [(hA.pow m).eq, ← pow_add, hthird] at h
      exact h
    have hi := ih (A^2) (Bᴴ*B) (hA.pow 2)
    change ‖(Bᴴ*B*(A^2)^(m-1)).trace‖^m ≤
      (((Bᴴ*B)ᴴ*(Bᴴ*B))^r).trace.re * (((A^2)^m).trace.re)^(m-1) at hi
    have hB : (Bᴴ*B)ᴴ = Bᴴ*B := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have hexp : 2*(m-1) = 2*m-2 := by omega
    rw [hB, ← pow_two (Bᴴ*B), ← pow_mul (Bᴴ*B) 2 r,
      ← pow_mul A 2 (m-1), hexp, ← pow_mul A 2 m] at hi
    change ‖u‖^m ≤ G*T^(m-1) at hi
    have hlower : u.re^m ≤ G*T^(m-1) :=
      (pow_le_pow_left₀ hu ((le_abs_self u.re).trans (Complex.abs_re_le_norm u)) m).trans hi
    change ‖z‖^(2*m) ≤ G*T^(2*m-1)
    calc
      _ = (‖z‖^2)^m := pow_mul _ _ _
      _ ≤ (u.re*T)^m := pow_le_pow_left₀ (sq_nonneg _) hstep _
      _ = u.re^m*T^m := mul_pow _ _ _
      _ ≤ (G*T^(m-1))*T^m := mul_le_mul_of_nonneg_right hlower (pow_nonneg hT _)
      _ = _ := by rw [mul_assoc, ← pow_add, hfirst]

/-- The Gram trace of a positive power is bounded by the powered ordinary Gram trace. -/
theorem trace_gram_power_le (B : Matrix I I ℂ) {r : ℕ} (hr : 0 < r) :
    ((Bᴴ*B)^r).trace.re ≤ (Bᴴ*B).trace.re^r := by
  simpa only [pow_one] using
    Spectrum.trace_power_le (posSemidef_conjTranspose_mul_self B) Nat.zero_lt_one hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
