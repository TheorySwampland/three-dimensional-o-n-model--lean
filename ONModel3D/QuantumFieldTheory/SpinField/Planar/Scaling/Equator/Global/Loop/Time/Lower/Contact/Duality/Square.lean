module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Square.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Join
import Mathlib.Tactic.Ring

/-! Expand the weighted signed response and its squared trace estimate. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Matrix
open Light.Slab.Cancellation (offsets)
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {I S : Type} [Fintype I] [Fintype S]

theorem paired_response (W : Matrix S S ℝ) (A B : ℕ → S → Matrix I I ℂ)
    (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (m L : ℕ) :
    paired (W ⊗ₖ W) (response A B p m L) =
      ∑ j ∈ offsets m, ∑ r ∈ offsets m, (p (Pi.single j 1) * star (p (Pi.single r 1))) •
        (crossPair W (A (early L j)) (A (early L r)) *
          (crossPair W (B (late L j)) (B (late L r)))ᵀ) := by
  let F (j : ℤ) (a : S × S) := A (early L j) a.1 * (B (late L j) a.2)ᵀ
  change crossPair (W ⊗ₖ W) (fun a => ∑ j ∈ offsets m, p (Pi.single j 1) • F j a)
    (fun a => ∑ r ∈ offsets m, p (Pi.single r 1) • F r a) = _
  rw [Square.crossPair_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ =>
    congrArg ((p (Pi.single j 1) * star (p (Pi.single r 1))) • ·)
      (Square.crossPair_mul_transpose W (A (early L j)) (B (late L j)) (A (early L r)) (B (late L r)))

@[expose] def squareTrace (W : Matrix S S ℝ) (A B : ℕ → S → Matrix I I ℂ)
    (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (m L : ℕ) : ℂ :=
  let U (j r : ℤ) := crossPair W (A (early L j)) (A (early L r))
  let V (j r : ℤ) := crossPair W (B (late L j)) (B (late L r))
  ∑ j ∈ offsets m, ∑ r ∈ offsets m, ∑ l ∈ offsets m, ∑ t ∈ offsets m,
    (p (Pi.single j 1) * star (p (Pi.single r 1)) * star (p (Pi.single l 1)) * p (Pi.single t 1)) *
      (U j r * (V j r)ᵀ * ((V l t).map (starRingEnd ℂ)) * (U l t)ᴴ).trace

private theorem trace_double_sum {T : Type*} (s : Finset T) (F : T → T → Matrix I I ℂ) :
    ((∑ j ∈ s, ∑ r ∈ s, F j r) * (∑ l ∈ s, ∑ t ∈ s, F l t)ᴴ).trace =
      ∑ j ∈ s, ∑ r ∈ s, ∑ l ∈ s, ∑ t ∈ s, (F j r * (F l t)ᴴ).trace := by
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.conjTranspose_sum, Matrix.mul_sum, Matrix.trace_sum]

theorem paired_square_trace (W : Matrix S S ℝ) (A B : ℕ → S → Matrix I I ℂ)
    (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (m L : ℕ) :
    let T := paired (W ⊗ₖ W) (response A B p m L)
    (T * Tᴴ).trace = squareTrace W A B p m L := by
  dsimp only
  rw [paired_response, trace_double_sum]
  unfold squareTrace
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => ?_
  have hc (T : Matrix (I × I) (I × I) ℂ) : Tᵀᴴ = T.map (starRingEnd ℂ) := by
    ext i k
    rfl
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, star_mul, star_star, hc,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, mul_assoc]
  ring

theorem paired_square_bound [DecidableEq I] (W : Matrix S S ℝ) (A B : ℕ → S → Matrix I I ℂ)
    (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (m L : ℕ) :
    ‖paired (W ⊗ₖ W) (response A B p m L)‖^2 ≤ (squareTrace W A B p m L).re := by
  let T := paired (W ⊗ₖ W) (response A B p m L)
  have h := (Light.Slab.gram_trace_bounds T 0).1
  simp only [pow_zero, pow_one, Matrix.trace_mul_comm Tᴴ T] at h
  exact h.trans_eq (congrArg Complex.re (paired_square_trace W A B p m L))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
