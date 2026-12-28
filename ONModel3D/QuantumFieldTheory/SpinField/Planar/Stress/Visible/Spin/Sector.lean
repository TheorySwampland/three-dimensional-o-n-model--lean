module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin.Axis
import Mathlib.Tactic.Linarith

/-! A diagonal difference and a shear are both odd under a quarter
turn in their plane. The two perpendicular half turns distinguish
them. At energy at most three the Gram inequality determines the
infinitesimal orbit from those three signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin

open StressTensor.Unitarity Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Turns (A : Angular E) where
  X : Turn A.X
  Y : Turn A.Y
  Z : Turn A.Z

variable {A : Angular E} {d : ℝ} {u : E}

structure ShearOrbit (A : Angular E) (u : E) : Prop where
  xx : A.X (A.X u) = -(4:ℝ) • u
  yy : A.Y (A.Y u) = -u
  zz : A.Z (A.Z u) = -u
  zx : A.Z (A.X u) = (2:ℝ) • A.Y u
  yx : A.Y (A.X u) = -(2:ℝ) • A.Z u

namespace Turns

variable (R : Turns A)

theorem energy (hp : A.Positive d) (hd : d ≤ 3) (hu : u ≠ 0)
    (hx : R.X.move (π/2) u = -u) : d = 3 := by
  exact hd.eq_or_lt.resolve_right fun h => (A.strict_speed hp h hu).not_ge (R.X.quarter hx)

theorem shear (hp : A.Positive d) (hd : d ≤ 3) (hx : R.X.move (π/2) u = -u)
    (hy : R.Y.move π u = -u) (hz : R.Z.move π u = -u) : ShearOrbit A u := by
  have h := A.casimir_le hp hd u
  rw [Angular.C_inner] at h
  have hX := R.X.quarter hx
  have hY := R.Y.half hy
  have hZ := R.Z.half hz
  have h₁ := pow_le_pow_left₀ (by positivity) hX 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hY 2
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) hZ 2
  obtain ⟨hxx, hzx, hyx⟩ := A.endpoint hp hd hX
  refine ⟨hxx, R.Y.square A.skewY hy ?_, R.Z.square A.skewZ hz ?_, hzx, hyx⟩
  · exact hY.antisymm' (le_of_sq_le_sq (by linarith only [h, h₁, h₃]) (norm_nonneg _))
  · exact hZ.antisymm' (le_of_sq_le_sq (by linarith only [h, h₁, h₂]) (norm_nonneg _))

theorem diagonal (hp : A.Positive d) (hd : d ≤ 3) (hx : R.X.move (π/2) u = -u)
    (hy : R.Y.move π u = u) (hz : R.Z.move π u = u) :
    ∃ w, ShearOrbit A w ∧ -A.X w = u := by
  let w := (1/4 : ℝ) • A.X u
  refine ⟨w, R.shear hp hd ?_ ?_ ?_, ?_⟩
  · simp only [w, map_smul, R.X.commute, hx, map_neg, smul_neg]
  · simp only [w, map_smul, reverseY R.Y hp hd hy, smul_neg]
  · simp only [w, map_smul, reverseZ R.Z hp hd hz, smul_neg]
  · have he := (A.endpoint hp hd (R.X.quarter hx)).1
    simp only [w, map_smul, he, smul_smul]
    norm_num

end Turns

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin
end
