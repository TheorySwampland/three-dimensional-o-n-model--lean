module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Block
import Mathlib.Tactic

/-! Realification of an arbitrary phase times a real matrix yields conjugate determinant factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter
open scoped Topology Matrix NNReal Real

open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

theorem complex_blocks (G : Matrix I I ℝ) (t : ℝ) (z : ℂ) :
    Complex.ofRealHom.mapMatrix (1 - t • rotation G z) =
      let A := 1 - ((t : ℂ) * z.re) • G.map Complex.ofReal
      let B := -(((t : ℂ) * z.im) • G.map Complex.ofReal)
      Matrix.fromBlocks A (-B) B A := by
  change (1 - t • rotation G z).map Complex.ofReal = _
  ext (i | i) (j | j) <;>
    simp [rotation, Matrix.one_apply, Matrix.smul_apply, mul_assoc, apply_ite Complex.ofReal]

theorem det_rotation (G : Matrix I I ℝ) (t : ℝ) (z : ℂ) :
    ((1 - t • rotation G z).det : ℂ) =
      (1 - ((t : ℂ) * z) • G.map Complex.ofReal).det *
      (1 - ((t : ℂ) * conj z) • G.map Complex.ofReal).det := by
  let A := 1 - ((t : ℂ) * z.re) • G.map Complex.ofReal
  let B := -(((t : ℂ) * z.im) • G.map Complex.ofReal)
  have hp : A + Complex.I • B = 1 - ((t : ℂ) * z) • G.map Complex.ofReal := by
    conv_rhs => rw [← Complex.re_add_im z]
    ext i j
    simp only [A, B, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.sub_apply,
      smul_eq_mul]
    ring
  have hm : A - Complex.I • B = 1 - ((t : ℂ) * conj z) • G.map Complex.ofReal := by
    rw [← Complex.re_add_im (conj z), Complex.conj_re, Complex.conj_im, Complex.ofReal_neg]
    ext i j
    simp only [A, B, Matrix.smul_apply, Matrix.neg_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  change Complex.ofRealHom (1 - t • rotation G z).det = _
  rw [RingHom.map_det, complex_blocks]
  exact (block_det A B).trans (by rw [hp, hm])

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler
end
