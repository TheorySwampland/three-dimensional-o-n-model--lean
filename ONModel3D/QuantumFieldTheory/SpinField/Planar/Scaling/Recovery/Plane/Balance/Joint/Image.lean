module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Ball.Attain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Ball.Compact

/-! The positive trace tests of a heated open panel form a compact convex family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open Optimize (D)
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {I K U : Type} [Fintype I] [Fintype K] [Fintype U]
    [DecidableEq I] [DecidableEq K] [DecidableEq U]
    (V : Matrix U (D I × K) ℝ) {M Z : Matrix (D I) (D I) ℝ} {H : Matrix U U ℝ}

def tests (M : Matrix (D I) (D I) ℝ) :=
  witness V M '' ball I

def testMap (M : Matrix (D I) (D I) ℝ) :
    Matrix (D I) (D I) ℝ →ₗ[ℝ] Matrix U U ℝ where
  toFun := witness V M
  map_add' X Y := by
    simp only [witness,Matrix.mul_add,Matrix.add_mul,reshuffle_add,add_kronecker]
  map_smul' c X := by
    simp only [witness,RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul,
      reshuffle_smul,smul_kronecker]

omit [DecidableEq I] [DecidableEq U] [Fintype U] in
theorem tests_nonempty (M : Matrix (D I) (D I) ℝ) : (tests V M).Nonempty :=
  (ball_nonempty I).image _

omit [DecidableEq I] [DecidableEq U] [Fintype U] in
theorem tests_convex (M : Matrix (D I) (D I) ℝ) : Convex ℝ (tests V M) :=
  (ball_convex I).linear_image (testMap V M)

omit [Fintype U] [DecidableEq I] [DecidableEq U] in
theorem tests_compact (M : Matrix (D I) (D I) ℝ) : IsCompact (tests V M) :=
  (ball_compact I).image (testMap V M).continuous_of_finiteDimensional

omit [DecidableEq U] [Fintype U] in
theorem test_nonneg (hm : 0 ≤ reshuffle M) :
    ∀ X ∈ tests V M, 0 ≤ X := by
  rintro _ ⟨Z,hz,rfl⟩
  exact witness_nonneg V hm hz

omit [DecidableEq U] in
theorem norm_witness (hm : 0 ≤ reshuffle M) (hm' : M.IsHermitian)
    (hh : 0 ≤ H) :
    ∃ Z ∈ ball I, (witness V M Z * H).trace =
      Real.sqrt ((beam V M H)ᵀ * beam V M H).trace := by
  obtain ⟨Z,hz,he⟩ := attain (beam_reshuffle V hm hh)
  exact ⟨Z,hz,(witness_trace V hm hm' hz H).trans he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
