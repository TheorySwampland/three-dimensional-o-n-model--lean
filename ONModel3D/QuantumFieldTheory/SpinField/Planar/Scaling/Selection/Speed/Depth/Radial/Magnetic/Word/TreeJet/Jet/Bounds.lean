module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Jet.Error
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Separate the common precision from the smaller test radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k n p j : ℕ} {r δ R M K α : ℝ} {v w x y : Direction}
variable {O I J Y : Type} [Fintype O] [Fintype I] [Fintype J] [Fintype Y]
    {a b : O → ℝ} {f g u d : O → Direction}

structure Bounds (k : ℕ) (r δ M : ℝ) (a b : O → ℝ) (f g u d : O → Direction) : Prop where
  near : ∀ o, coeff 0 (d o) = 1
  left : ∀ o, 0 ≤ a o
  right : ∀ o, 0 ≤ b o
  joint : square k r a f ≤ M
  remote : square k r a g ≤ M
  product : square k r b g ≤ M
  distance : (∑ o, |a o-b o|) ≤ (M^8)⁻¹
  determinant : defect k r a f g u d ≤ (M^8)⁻¹
  base : square k r a (cut k r δ d) ≤ (M^8)⁻¹
  inner : square k r a (cut k r δ u) ≤ (M^8)⁻¹

theorem simplified (hM : 16 ≤ M) :
    2*(M^8)⁻¹ + M^4*(3*(M^8)⁻¹+(M^8)⁻¹+(M^8)⁻¹) +
      (M^4)⁻¹*(M+4*M+3*M) ≤ M⁻¹ := by
  have hp : 0 < M := by linarith only [hM]
  have hm : 1 ≤ M := by linarith only [hM]
  field_simp
  linarith only [one_le_pow₀ hm (n := 5),pow_le_pow_right₀ hm (show 4 ≤ (5:ℕ) by decide),
    mul_le_mul_of_nonneg_left hM (pow_nonneg hp.le 5),
    pow_le_pow_right₀ hm (show 6 ≤ (7:ℕ) by decide)]


theorem Bounds.estimate (h : Bounds k r δ M a b f g u d)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1/2) (hM : 16 ≤ M) :
    ∑ o, testNorm k r (gap k r δ a b f g u d o) ≤ M⁻¹ := by
  have hp : 0 < M := by linarith only [hM]
  refine (gap_sum hδ hd h.near (pow_pos hp 4) h.left h.right).trans
    (le_trans ?_ (simplified hM))
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h.determinant zero_le_two)
    (mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left h.distance (by norm_num)) h.base) h.inner)
      (by positivity)))
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h.joint
      (mul_le_mul_of_nonneg_left h.remote (by norm_num)))
      (mul_le_mul_of_nonneg_left h.product (by norm_num))) (by positivity))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
