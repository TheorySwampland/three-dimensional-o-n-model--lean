module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Price
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! Differentiating one common real weight transports a paired
insertion through each binary tensor square. No differentiation of
the positive square root is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize

open Matrix
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {L : ℝ} {h x y : Matrix I I ℝ}

private noncomputable def pair (I : Type) [Fintype I] [DecidableEq I] :
    Matrix I I ℝ →L[ℝ] Matrix I I ℝ →L[ℝ] Matrix (D I) (D I) ℝ :=
  (Matrix.kroneckerBilinear (R := ℝ) (α := ℝ) (l := I) (m := I)
    (n := I) (p := I)).toContinuousBilinearMap

private theorem continuous_twice (I : Type) [Fintype I] [DecidableEq I] :
    Continuous (twice (I := I)) :=
  (pair I).continuous.clm_apply continuous_id

private theorem twice_step {f : ℝ → Matrix I I ℝ} (he : f 0 = h*h)
    (hf : HasDerivAt f (h*x*h) 0) :
    twice (f 0) = twice h * twice h ∧
    HasDerivAt (fun t => twice (f t)) (twice h * lift x * twice h) 0 := by
  have ht := (pair I).hasDerivAt_of_bilinear (fun _ => hf) (fun _ => hf)
  refine ⟨by rw [he,twice,twice,mul_kronecker_mul],ht.congr_deriv ?_⟩
  change f 0 ⊗ₖ (h*x*h) + (h*x*h) ⊗ₖ f 0 = _
  rw [he,lift,twice,Matrix.mul_add,Matrix.add_mul,← mul_kronecker_mul,
    ← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_one,add_comm]

set_option synthInstance.maxSize 512 in
theorem price_continuous (P : Matrix (G I) (G I) ℝ) : Continuous (price P) := by
  have h₁ := continuous_twice I
  have h₂ := (continuous_twice _).comp h₁
  have h₃ := (continuous_twice _).comp h₂
  have h₄ := (continuous_twice _).comp h₃
  exact (continuous_const.mul h₄).matrix_trace

set_option synthInstance.maxSize 512 in
theorem price_deriv (P : Matrix (G I) (G I) ℝ) {f : ℝ → Matrix I I ℝ}
    (he : f 0 = h*h) (hf : HasDerivAt f (h*x*h) 0) :
    HasDerivAt (fun t => price P (f t))
      (P * (copies h * insert x * copies h)).trace 0 := by
  obtain ⟨ha,h₁⟩ := twice_step he hf
  obtain ⟨hb,h₂⟩ := twice_step ha h₁
  obtain ⟨hc,h₃⟩ := twice_step hb h₂
  have h₄ := (twice_step hc h₃).2
  let tr := (Matrix.traceLinearMap (G I) ℝ ℝ).toContinuousLinearMap
  exact tr.hasFDerivAt.comp_hasDerivAt 0 (h₄.const_mul P)

theorem Shared.deriv {P : Matrix (G I) (G I) ℝ} {p : Matrix I I ℝ}
    (hs : Shared (tilt P h) p) (hp : P.PosSemidef) (ht : P.trace = 1)
    (hh : h.PosDef) {f : ℝ → Matrix I I ℝ} (he : f 0 = h)
    (hf : HasDerivAt f (CFC.sqrt h * x * CFC.sqrt h) 0) :
    HasDerivAt (fun t => Real.log (price P (f t))) (16 * (p*x).trace) 0 := by
  have hy := price_deriv P (he.trans (CFC.sqrt_mul_sqrt_self h hh.posSemidef.nonneg).symm) hf
  have hz := hy.log (by rw [he]; exact (price_pos hp ht hh).ne')
  exact hz.congr_deriv (by rw [he]; exact hs.test x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize
