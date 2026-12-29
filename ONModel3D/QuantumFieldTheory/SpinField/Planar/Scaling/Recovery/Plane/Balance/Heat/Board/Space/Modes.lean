module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Power.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Modes

/-! Absorb two spatial buffers into the endpoint reads and expand only
the remaining middle heat gap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open Matrix
open UniqueCFT.Entropy.SSA (Resolution)
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {T : Matrix J J ℝ} {ρ z C r s ε : ℝ}

private theorem modes_of_resolution (A : J → Matrix I I ℝ) (d : Resolution T)
    (hρ : 0 < ρ) (hd : ∀ i, d.val i ≤ ρ) (hz : 0 < z) (b g : ℕ) {m : ℕ}
    (hp : 0 ≤ Board.sew A (T ^ (2 * b))) (hs : 0 < s) (hm : (m : ℝ) ≤ g * s)
    (hb : ρ ^ g / z * (Board.sew A (T ^ (2 * b))).trace ≤ Real.exp (C * r) ^ 2)
    (ht : (T ^ m).trace / ρ ^ m ≤ Real.exp (ε * r)) :
    Heat.Modes (z⁻¹ • Board.sew A (T ^ (2 * b + g))) C r s ε := by
  have hT : T.IsHermitian := by
    rw [d.factor, ← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_mul_mul_conjTranspose d.U (isHermitian_diagonal d.val)
  have h := Heat.of_board d hρ hz hd (bound A hT b hp) hs hm hb ht
  rwa [glue A hT b g] at h

theorem modes (A : J → Matrix I I ℝ) (hT : T.PosSemidef)
    (hρ : 0 < ρ) (hTρ : ‖T‖ ≤ ρ) (hz : 0 < z) (b g : ℕ) {m : ℕ}
    (hp : 0 ≤ Board.sew A (T ^ (2 * b))) (hs : 0 < s) (hm : (m : ℝ) ≤ g * s)
    (hb : ρ ^ g / z * (Board.sew A (T ^ (2 * b))).trace ≤ Real.exp (C * r) ^ 2)
    (ht : (T ^ m).trace / ρ ^ m ≤ Real.exp (ε * r)) :
    Heat.Modes (z⁻¹ • Board.sew A (T ^ (2 * b + g))) C r s ε := by
  obtain ⟨d, hd⟩ := real_spectrum hT
  exact modes_of_resolution A d hρ (fun i => (hd i).trans hTρ) hz b g hp hs hm hb ht

theorem modes_quarter (A : J → Matrix I I ℝ) (hT : T.PosSemidef)
    (hρ : 0 < ρ) (hTρ : ‖T‖ ≤ ρ) (hz : 0 < z) (q : ℕ) {m : ℕ}
    (hp : 0 ≤ Board.sew A (T ^ (2 * q))) (hs : 0 < s) (hm : (m : ℝ) ≤ 2 * q * s)
    (hb : ρ ^ (2 * q) / z * (Board.sew A (T ^ (2 * q))).trace ≤ Real.exp (C * r) ^ 2)
    (ht : (T ^ m).trace / ρ ^ m ≤ Real.exp (ε * r)) :
    Heat.Modes (z⁻¹ • Board.sew A (T ^ (4 * q))) C r s ε := by
  have hm' : (m : ℝ) ≤ (↑(2 * q : ℕ) : ℝ) * s := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm
  simpa only [show 2 * q + 2 * q = 4 * q by omega] using
    modes A hT hρ hTρ hz q (2 * q) hp hs hm' hb ht

theorem modes_tensor {J₁ J₂ : Type} [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂]
    {S : Matrix J₁ J₁ ℝ} {U : Matrix J₂ J₂ ℝ} (A : J₁ × J₂ → Matrix I I ℝ)
    (d : Resolution S) (e : Resolution U) {L K : ℝ} (hL : 0 < L) (hK : 0 < K)
    (hd : ∀ i, d.val i ≤ L) (he : ∀ j, e.val j ≤ K) (hz : 0 < z) (b g : ℕ) {m : ℕ}
    (hp : 0 ≤ Board.sew A ((S ⊗ₖ U) ^ (2 * b))) (hs : 0 < s) (hm : (m : ℝ) ≤ g * s)
    (hb : (L * K) ^ g / z * (Board.sew A ((S ⊗ₖ U) ^ (2 * b))).trace ≤ Real.exp (C * r) ^ 2)
    (ht : (S ^ m).trace / L ^ m * ((U ^ m).trace / K ^ m) ≤ Real.exp (ε * r)) :
    Heat.Modes (z⁻¹ • Board.sew A ((S ⊗ₖ U) ^ (2 * b + g))) C r s ε := by
  obtain ⟨f, hf⟩ := tensor_resolution d e hL hK hd he
  refine modes_of_resolution A f (mul_pos hL hK) hf hz b g hp hs hm hb ?_
  rwa [relative_product]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
