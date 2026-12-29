module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Tail.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Spectrum.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Averaging over two measured rings

The branch marginals are averaged with the actual joint probabilities
of the rings. Only the retained part is compared to their product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Tail

open Matrix Real UniqueCFT.Entropy
open scoped Kronecker MatrixOrder

variable {I J U V : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype U] [Fintype V]

def badMass (w : U → V → ℝ) (a : U → ℝ) (b : V → ℝ) (L : ℝ) : ℝ :=
  ∑ i, ∑ j, if exp L * a i * b j < w i j then w i j else 0

private theorem weighted_trace {K : Type*} [Fintype K] {M : Type*} [Fintype M]
    (d : K → Matrix M M ℝ) (w : K → ℝ) (E : Matrix M M ℝ) :
    ((∑ k, w k • d k) * E).trace = ∑ k, w k * (d k * E).trace := by
  simp only [Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul]

private theorem sum_trace {K : Type*} [Fintype K] {M : Type*} [Fintype M]
    (d : K → Matrix M M ℝ) (E : Matrix M M ℝ) :
    ((∑ k, d k) * E).trace = ∑ k, (d k * E).trace := by
  simp only [Matrix.sum_mul, trace_sum]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
private theorem traceRight_weighted {K : Type*} [Fintype K]
    (d : K → Matrix (I × J) (I × J) ℝ) (w : K → ℝ) :
    traceRight (∑ k, w k • d k) = ∑ k, w k • traceRight (d k) := by
  ext x y
  simp only [traceRight_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem traceLeft_weighted {K : Type*} [Fintype K]
    (d : K → Matrix (I × J) (I × J) ℝ) (w : K → ℝ) :
    traceLeft (∑ k, w k • d k) = ∑ k, w k • traceLeft (d k) := by
  ext x y
  simp only [traceLeft_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

variable {ρ : Matrix (I × J) (I × J) ℝ} {D : U → V → Matrix (I × J) (I × J) ℝ}
    {A : U → Matrix I I ℝ} {B : V → Matrix J J ℝ} {w : U → V → ℝ}
    {a : U → ℝ} {b : V → ℝ}

theorem at_level (hw : ∀ i j, 0 ≤ w i j) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hD : ∀ i j, (D i j).PosSemidef) (ht : ∀ i j, (D i j).trace = 1)
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ j, (B j).PosSemidef)
    (hρ : ρ = ∑ i, ∑ j, w i j • D i j)
    (hl : ∀ i, (∑ j, w i j • traceRight (D i j)) = a i • A i)
    (hr : ∀ j, (∑ i, w i j • traceLeft (D i j)) = b j • B j)
    (L : ℝ) {E : Matrix (I × J) (I × J) ℝ} (hE : E.PosSemidef) (he : E ≤ 1) :
    (ρ * E).trace ≤ 2 * exp (3 * L) * (Mutual.product ρ * E).trace +
      2 * ((∑ i, a i * Spectrum.loss (A i) (hA i) L) +
        (∑ j, b j * Spectrum.loss (B j) (hB j) L)) + badMass w a b L := by
  choose P hP hp hpa hpl using fun i => Spectrum.projection (hA i) L
  choose Q hQ hq hqb hqr using fun j => Spectrum.projection (hB j) L
  let le (i : U) (j : V) := (traceRight (D i j) * (1 - P i)).trace
  let re (i : U) (j : V) := (traceLeft (D i j) * (1 - Q j)).trace
  let te (i : U) (j : V) := ((A i ⊗ₖ B j) * E).trace
  have h₁ (i : U) (j : V) : 0 ≤ le i j :=
    Cut.positive (traceRight_posSemidef (hD i j)) (complement_nonneg (hP i) (hp i))
  have h₂ (i : U) (j : V) : 0 ≤ re i j :=
    Cut.positive (traceLeft_posSemidef (hD i j)) (complement_nonneg (hQ j) (hq j))
  have h₃ (i : U) (j : V) : 0 ≤ te i j := Cut.positive ((hA i).kronecker (hB j)) hE
  have hbranch (i : U) (j : V) :
      w i j * (D i j * E).trace ≤ (2 * exp (3 * L)) * (a i * b j * te i j) +
        2 * (w i j * le i j + w i j * re i j) +
        (if exp L * a i * b j < w i j then w i j else 0) := by
    split_ifs with hh
    · have h := trace_mono_right (hD i j) he
      rw [Matrix.mul_one, ht i j] at h
      have h' : w i j * (D i j * E).trace ≤ w i j := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h (hw i j)
      have hterm := mul_nonneg (mul_nonneg (ha i) (hb j)) (h₃ i j)
      have hlos := add_nonneg (mul_nonneg (hw i j) (h₁ i j)) (mul_nonneg (hw i j) (h₂ i j))
      exact h'.trans (le_add_of_nonneg_left (add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (exp_pos _).le) hterm)
        (mul_nonneg (by norm_num) hlos)))
    have h := compress_pair (hD i j) (ht i j) hE he (hB j)
      (hP i) (hp i) (hQ j) (hq j) (hpa i) (hqb j)
    change (D i j * E).trace ≤ 2 * exp (2 * L) * te i j + 2 * (le i j + re i j) at h
    calc
      _ ≤ w i j * (2 * exp (2 * L) * te i j + 2 * (le i j + re i j)) :=
        mul_le_mul_of_nonneg_left h (hw i j)
      _ ≤ (exp L * a i * b j) * (2 * exp (2 * L) * te i j) +
          w i j * (2 * (le i j + re i j)) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_of_not_gt hh)
          (mul_nonneg (mul_nonneg (by norm_num) (exp_pos _).le) (h₃ i j))) le_rfl
      _ = _ := by rw [← show exp L * exp (2 * L) = exp (3 * L) by
        rw [← exp_add]; congr 1; ring]; ring
  have hlt (i : U) : (∑ j, w i j * le i j) = a i * Spectrum.loss (A i) (hA i) L := by
    change (∑ j, w i j * (traceRight (D i j) * (1 - P i)).trace) = _
    rw [← weighted_trace, hl i, Matrix.smul_mul, trace_smul, smul_eq_mul, hpl i]
  have hrt (j : V) : (∑ i, w i j * re i j) = b j * Spectrum.loss (B j) (hB j) L := by
    change (∑ i, w i j * (traceLeft (D i j) * (1 - Q j)).trace) = _
    rw [← weighted_trace, hr j, Matrix.smul_mul, trace_smul, smul_eq_mul, hqr j]
  have hσ : (Mutual.product ρ * E).trace = ∑ i, ∑ j, a i * b j * te i j := by
    have hl' : traceRight ρ = ∑ i, a i • A i := by
      rw [hρ, show (∑ i, ∑ j, w i j • D i j) = ∑ i, (1 : ℝ) • (∑ j, w i j • D i j) by
        simp only [one_smul]]
      simp_rw [traceRight_weighted, hl, one_smul]
    have hr' : traceLeft ρ = ∑ j, b j • B j := by
      rw [hρ, Finset.sum_comm, show (∑ j, ∑ i, w i j • D i j) =
        ∑ j, (1 : ℝ) • (∑ i, w i j • D i j) by simp only [one_smul]]
      simp_rw [traceLeft_weighted, hr, one_smul]
    have hex : (∑ i, a i • A i) ⊗ₖ (∑ j, b j • B j) =
        ∑ i, ∑ j, (a i * b j) • (A i ⊗ₖ B j) := by
      ext x y
      simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [Mutual.product, hl', hr', hex, sum_trace]
    simp_rw [weighted_trace]
    rfl
  have ht' : (ρ * E).trace = ∑ i, ∑ j, w i j * (D i j * E).trace := by
    rw [hρ, sum_trace]
    simp_rw [weighted_trace]
  rw [ht', hσ, badMass, ← show (∑ i, ∑ j, w i j * le i j) = _ from Finset.sum_congr rfl
    (fun i _ => hlt i), ← show (∑ i, ∑ j, w i j * re i j) = _ from
      Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => hrt j)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hbranch i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Tail
end
