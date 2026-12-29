module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Fidelity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Test

/-! Insert the optimal weighted marginal trace test in both copies of a reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix

open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype L]
    {P Q : Matrix (I × I) (I × I) ℝ} {a b : Matrix I I ℝ}

private theorem contract_mul {N : Type*} [Fintype N] [DecidableEq N]
    {A B : Matrix N N ℝ} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 :=
  (norm_mul_le A B).trans ((mul_le_of_le_one_left (norm_nonneg B) ha).trans hb)

theorem probe_trace (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (ha : a.PosDef) (hb : b.PosDef) (hc : P ≤ a ⊗ₖ a) (hd : Q ≤ b ⊗ₖ b)
    {Z : Matrix I I ℝ} (hz : ‖Z‖ ≤ 1) :
    let B := (CFC.sqrt b)⁻¹ * Z * (CFC.sqrt a)⁻¹
    (P * Q * (B ⊗ₖ B)).trace ≤ fidelity P Q := by
  intro B
  let U := CFC.sqrt Q * (B ⊗ₖ B) * CFC.sqrt P
  have hu : ‖U‖ ≤ 1 := by
    unfold U B
    rw [mul_kronecker_mul,mul_kronecker_mul,← mul_assoc,← mul_assoc,
      mul_assoc _ ((CFC.sqrt a)⁻¹ ⊗ₖ (CFC.sqrt a)⁻¹)]
    exact contract_mul (contract_mul (cap_contract_right hq hb hd) (kron_contraction hz hz))
      (cap_contract hp ha hc)
  have he : ((CFC.sqrt P * CFC.sqrt Q)*U).trace = (P*Q*(B ⊗ₖ B)).trace := by
    unfold U
    rw [← mul_assoc,← mul_assoc,trace_mul_comm _ (CFC.sqrt P)]
    rw [← mul_assoc,← mul_assoc,← mul_assoc,CFC.sqrt_mul_sqrt_self P hp,
      mul_assoc P,CFC.sqrt_mul_sqrt_self Q hq]
  have ht := trace_test (CFC.sqrt P * CFC.sqrt Q) U hu
  rw [he] at ht
  exact (le_abs_self _).trans ht

theorem probe (X : J → Matrix I I ℝ) (Y : L → Matrix I I ℝ)
    (hp : 0 ≤ reflected X) (hq : 0 ≤ reflected Y)
    (hx : (reflected X).trace = 1) (hy : (reflected Y).trace = 1)
    (ha : a.PosDef) (hb : b.PosDef)
    (hc : reflected X ≤ a ⊗ₖ a) (hd : reflected Y ≤ b ⊗ₖ b) :
    nuclear ((CFC.sqrt a)⁻¹ * (marginal X * marginal Y) * (CFC.sqrt b)⁻¹) ^ 2 ≤
      fidelity (reflected X) (reflected Y) := by
  obtain ⟨Z,hz,he⟩ :=
    trace_attain ((CFC.sqrt a)⁻¹ * (marginal X * marginal Y) * (CFC.sqrt b)⁻¹)
  let B := (CFC.sqrt b)⁻¹ * Z * (CFC.sqrt a)⁻¹
  have ht : (marginal X * marginal Y * B).trace =
      ((CFC.sqrt a)⁻¹ * (marginal X * marginal Y) * (CFC.sqrt b)⁻¹ * Z).trace := by
    unfold B
    rw [← mul_assoc,trace_mul_comm _ (CFC.sqrt a)⁻¹]
    simp only [mul_assoc]
  rw [← he,← ht]
  exact (reflected_trace X Y B hx hy).trans (probe_trace hp hq ha hb hc hd hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
