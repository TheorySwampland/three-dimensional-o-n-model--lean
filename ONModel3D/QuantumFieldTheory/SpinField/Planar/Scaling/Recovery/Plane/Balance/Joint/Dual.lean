module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Image
import Mathlib.Tactic.Linarith

/-! Simultaneously bound both reciprocal time panels by the fidelity of their dual tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open Optimize (D)
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker


variable {I J K U : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype U]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq U]
    (V : Matrix U (D I × K) ℝ) (W : Matrix U (D J × K) ℝ)
    {M : Matrix (D I) (D I) ℝ} {N : Matrix (D J) (D J) ℝ}

def panelNorm (M : Matrix (D I) (D I) ℝ) (H : Matrix U U ℝ) :=
  Real.sqrt ((beam V M H)ᵀ * beam V M H).trace

theorem joint_test (hm : 0 ≤ reshuffle M) (hm' : M.IsHermitian)
    (hn : 0 ≤ reshuffle N) (hn' : N.IsHermitian) {a : ℝ}
    (hb : ∀ Z ∈ ball I, ∀ Y ∈ ball J, fidelity (witness V M Z) (witness W N Y) < a) :
    ∃ H : Matrix U U ℝ, H.PosDef ∧ panelNorm V M H * panelNorm W N H⁻¹ < a^2 := by
  obtain ⟨H,hh,h⟩ := exchange (a := a) (tests_nonempty V M) (tests_nonempty W N)
    (tests_compact V M) (tests_compact W N) (tests_convex V M) (tests_convex W N)
    (test_nonneg V hm) (test_nonneg W hn)
    (by rintro _ ⟨Z,hz,rfl⟩ _ ⟨Y,hy,rfl⟩; exact hb Z hz Y hy)
  obtain ⟨Z,hZ,he⟩ := norm_witness V hm hm' hh.posSemidef.nonneg
  obtain ⟨Y,hY,hf⟩ := norm_witness W hn hn' hh.inv.posSemidef.nonneg
  have hj := h _ ⟨Z,hZ,rfl⟩ _ ⟨Y,hY,rfl⟩
  rw [value,he,hf] at hj
  let x := panelNorm V M H
  let y := panelNorm W N H⁻¹
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  change (x+y)/2 < a at hj
  have hl := pow_lt_pow_left₀ hj (div_nonneg (add_nonneg hx hy) (by norm_num : (0:ℝ) ≤ 2)) (by decide : (2:ℕ) ≠ 0)
  refine ⟨H,hh,lt_of_le_of_lt ?_ hl⟩
  change x*y ≤ _
  nlinarith only [sq_nonneg (x-y)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
