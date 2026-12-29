module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Tensor

/-! A single marginal controls the fourfold lift of any matrix
insertion. In particular it controls the logarithmic tangent with
coefficient sixteen, for the original and the inverse weight alike. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize

open Matrix
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
open UniqueCFT.Entropy.SSA (Resolution)

variable {I : Type} [Fintype I] [DecidableEq I] {L : ℝ} {h x y : Matrix I I ℝ}
variable {P : Matrix (G I) (G I) ℝ} {p : Matrix I I ℝ}

theorem resolution (d : Resolution h) (hd : ∀ i, 0 < d.val i) :
    ∃ d' : Resolution (copies h), (∀ i, 0 < d'.val i) ∧ logarithm d' = insert (logarithm d) := by
  unfold copies
  have h₁ := tensor_pos d hd
  have h₂ := tensor_pos _ h₁
  have h₃ := tensor_pos _ h₂
  refine ⟨tensor (tensor (tensor (tensor d))),tensor_pos _ h₃,?_⟩
  rw [log_tensor _ h₃,log_tensor _ h₂,log_tensor _ h₁,log_tensor d hd]
  rfl

theorem price_pos (hp : P.PosSemidef) (ht : P.trace = 1) (hh : h.PosDef) :
    0 < price P h := by
  let d := Resolution.spectral hh.posSemidef
  have hd : ∀ i, 0 < d.val i := hh.eigenvalues_pos
  obtain ⟨d',hd',_⟩ := resolution d hd
  exact trace_pos d' hd' hp ht

theorem Shared.test (hs : Shared (tilt P h) p) (x : Matrix I I ℝ) :
    (P * (copies (CFC.sqrt h) * insert x * copies (CFC.sqrt h))).trace / price P h =
      16 * (p*x).trace := by
  rw [← hs x,tilt,Matrix.smul_mul,trace_smul,smul_eq_mul,div_eq_inv_mul]
  let C := copies (CFC.sqrt h)
  change _ * (P * (C * insert x * C)).trace = _ * (C * P * C * insert x).trace
  rw [trace_mul_cycle',← Matrix.mul_assoc C P,← Matrix.mul_assoc]

set_option synthInstance.maxSize 512 in
theorem Shared.log_lower (hs : Shared (tilt P h) p) (hp : P.PosSemidef) (ht : P.trace = 1)
    (hh : 0 ≤ h) (d : Resolution h) (hd : ∀ i, 0 < d.val i) :
    Real.log (price P h) ≤ 16 * (p * logarithm d).trace := by
  obtain ⟨d',hd',he⟩ := resolution d hd
  have hx := trace_tangent d' hd' hp ht
  rw [he,sqrt_copies hh] at hx
  exact hx.trans_eq (hs.test _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize
