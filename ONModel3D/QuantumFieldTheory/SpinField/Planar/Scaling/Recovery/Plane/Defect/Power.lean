module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Angular
import UniqueCFT.Entropy.MatrixOverlap
import Mathlib.Tactic.Ring

/-! Positive trace moments bound the defect transfer norm without a dimension factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect

open Matrix
open Scaling.Equator.Loop.Time.Light.Slab
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

variable {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L]

private theorem trace_complex_pow (A : Matrix I I ℝ) (m : ℕ) :
    ((A.map Complex.ofReal)^m).trace.re = (A^m).trace := by
  change (((A.map Complex.ofRealHom)^m).trace).re = _
  rw [← Matrix.map_pow,← AddMonoidHom.map_trace Complex.ofRealHom]
  exact Complex.ofReal_re _

private theorem real_trace_pow_lower {A : Matrix I I ℝ} (hA : A.PosSemidef)
    {m : ℕ} (hm : 0 < m) : ‖A‖^m ≤ (A^m).trace := by
  simpa only [← Balance.Heat.Board.norm_map_ofReal A,trace_complex_pow A m] using
    Spectrum.trace_pow_lower (UniqueCFT.Entropy.complexLift_posSemidef hA) hm

private theorem real_trace_pow_upper {A : Matrix I I ℝ} (hA : A.PosSemidef)
    (m : ℕ) : (A^m).trace ≤ (Fintype.card I : ℝ) * ‖A‖^m := by
  simpa only [← Balance.Heat.Board.norm_map_ofReal A,trace_complex_pow A m] using
    Spectrum.trace_pow_upper (UniqueCFT.Entropy.complexLift_posSemidef hA) m

theorem power_bound (K : Matrix I I ℝ) (B : Matrix J J ℝ) (C : Matrix L L ℝ)
    (hK : K.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) (t l : ℕ)
    (htrace : ∀ a : ℕ, 0 < a →
      (B^a).trace^(4*l^2) ≤ (K^(a*t)).trace^(8*(l^2-1)) * (C^a).trace^(l^2)) :
    ‖B‖^(4*l^2) ≤ ‖K‖^(8*t*(l^2-1)) * C.trace^(l^2) := by
  let n := l^2
  let d := 4*n
  let e := 8*(n-1)
  let k := t*e
  have hk : 8*t*(l^2-1) = k := by dsimp only [k,e,n]; ring
  rw [hk]
  change ‖B‖^d ≤ ‖K‖^k * C.trace^n
  refine Chess.le_of_power_bound (C := (Fintype.card I : ℝ)^e)
    (mul_nonneg (pow_nonneg (norm_nonneg K) k) (pow_nonneg hC.trace_nonneg n)) ?_
  intro a ha
  have hCa : (C^a).trace ≤ C.trace^a := by
    simpa only [pow_one] using Spectrum.real_trace_power_le hC Nat.zero_lt_one ha
  calc
    _ = (‖B‖^a)^d := by rw [← pow_mul,← pow_mul,Nat.mul_comm d a]
    _ ≤ (B^a).trace^d :=
      pow_le_pow_left₀ (pow_nonneg (norm_nonneg B) a) (real_trace_pow_lower hB ha) d
    _ ≤ (K^(a*t)).trace^e * (C^a).trace^n := htrace a ha
    _ ≤ ((Fintype.card I : ℝ) * ‖K‖^(a*t))^e * (C.trace^a)^n :=
      mul_le_mul (pow_le_pow_left₀ (hK.pow (a*t)).trace_nonneg (real_trace_pow_upper hK (a*t)) e)
        (pow_le_pow_left₀ (hC.pow a).trace_nonneg hCa n)
        (pow_nonneg (hC.pow a).trace_nonneg n)
        (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg K) _)) e)
    _ = _ := by
      simp only [mul_pow,← pow_mul]
      rw [show a*t*e = k*a by dsimp only [k]; ac_rfl,Nat.mul_comm a n]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect
end
