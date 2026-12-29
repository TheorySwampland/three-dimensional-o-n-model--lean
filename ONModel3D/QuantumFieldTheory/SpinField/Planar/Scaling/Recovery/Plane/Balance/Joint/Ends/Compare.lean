module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Ends.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Monotone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Dual
import Mathlib.Tactic.Ring

/-! Separate both witnesses and choose one reciprocal weight for all four end tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Ends

open Matrix
open Optimize (D)
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

open UniqueCFT.Entropy.SSA (Resolution)

theorem dominated {I J U : Type} [Fintype I] [Fintype J] [Fintype U]
    [DecidableEq I] [DecidableEq J] [DecidableEq U]
    {R S : Matrix U U ℝ} (P : I → Matrix U U ℝ) (Q : J → Matrix U U ℝ)
    (x : I → ℝ) (y : J → ℝ) (hp : ∀ i, 0 ≤ P i) (hq : ∀ j, 0 ≤ Q j)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hr : 0 ≤ R) (hrp : R ≤ ∑ i, (x i)^2 • P i)
    (hs : 0 ≤ S) (hsq : S ≤ ∑ j, (y j)^2 • Q j)
    {b : ℝ} (hb : ∀ i j, fidelity (P i) (Q j) ≤ b) :
    fidelity R S ≤ (∑ i, x i) * (∑ j, y j) * b := by
  refine (fidelity_mono hr hrp hs hsq).trans ?_
  refine (fidelity_sum_le _ _ (fun i => ((hp i).posSemidef.smul (sq_nonneg _)).nonneg)
    (fun j => ((hq j).posSemidef.smul (sq_nonneg _)).nonneg)).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, x i * y j * b := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [fidelity_smul (hp i) (hq j) (sq_nonneg _) (sq_nonneg _),
        Real.sqrt_sq (hx i),Real.sqrt_sq (hy j)]
      exact mul_le_mul_of_nonneg_left (hb i j) (mul_nonneg (hx i) (hy j))
    _ = _ := by simp only [← Finset.sum_mul,← Finset.mul_sum]

variable {I J K U : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype U]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq U]
    {V : Matrix U (D I × K) ℝ} {W : Matrix U (D J × K) ℝ}
    {T : Matrix (D I) (D I) ℝ} {S : Matrix (D J) (D J) ℝ} {b : ℝ}

theorem Bound.compare (hb : Bound V W b) (a : ℕ)
    (d : Resolution T) (e : Resolution S)
    (ht : 0 ≤ reshuffle T) (hs : 0 ≤ reshuffle S)
    {Z : Matrix (D I) (D I) ℝ} {Y : Matrix (D J) (D J) ℝ}
    (hz : Z ∈ ball I) (hy : Y ∈ ball J) :
    fidelity (witness V (T^(2*a)) Z) (witness W (S^(2*a)) Y) ≤
      4 * (T^a).trace ^ 2 * (S^a).trace ^ 2 * b := by
  let P (p : D I × D I) := piece V (cap (endpoint d p.1)) (cap (endpoint d p.2))
  let Q (p : D J × D J) := piece W (cap (endpoint e p.1)) (cap (endpoint e p.2))
  refine (dominated P Q (cost d a) (cost e a)
    (fun _ => piece_nonneg V (cap_nonneg _) (cap_nonneg _))
    (fun _ => piece_nonneg W (cap_nonneg _) (cap_nonneg _))
    (cost_nonneg d a) (cost_nonneg e a)
    (witness_nonneg V (reshuffle_pow ht _) hz) (witness_le d V a ht hz)
    (witness_nonneg W (reshuffle_pow hs _) hy) (witness_le e W a hs hy)
    (fun p q => hb _ _ _ _ (cap_endpoint d p.1) (cap_endpoint d p.2)
      (cap_endpoint e q.1) (cap_endpoint e q.2))).trans_eq ?_
  rw [cost_sum d,cost_sum e]
  ring

theorem Bound.test (hb : Bound V W b) (a : ℕ)
    (hT : T.PosSemidef) (ht : 0 ≤ reshuffle T)
    (hS : S.PosSemidef) (hs : 0 ≤ reshuffle S)
    {c : ℝ} (hc : 4 * (T^a).trace ^ 2 * (S^a).trace ^ 2 * b < c) :
    ∃ H : Matrix U U ℝ, H.PosDef ∧
      panelNorm V (T^(2*a)) H * panelNorm W (S^(2*a)) H⁻¹ < c^2 := by
  refine joint_test V W (reshuffle_pow ht _) (hT.pow _).isHermitian
    (reshuffle_pow hs _) (hS.pow _).isHermitian ?_
  intro Z hz Y hy
  exact (hb.compare a (Resolution.spectral hT) (Resolution.spectral hS) ht hs hz hy).trans_lt hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Ends
end
