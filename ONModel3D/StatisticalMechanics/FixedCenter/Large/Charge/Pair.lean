module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Turn

/-! Two anticommuting complex structures with the same range. A real rotation
carries the first one to any combination of the two, and the opposite signs
of the first are joined by such a path, continuity/smooth-charge.md, lines
83–92. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open scoped InnerProductSpace

/-- Two anticommuting turns of the same coordinates. -/
structure Pair (N : ℕ+) where
  first : Turn N
  second : Turn N
  square : ∀ x, second.op (second.op x) = first.op (first.op x)
  anti : ∀ x, second.op (first.op x) = -first.op (second.op x)

namespace Pair

variable {N : ℕ+} (P : Pair N)

/-- The combination of the two structures at an angle. -/
def mix (φ : ℝ) : Turn N where
  op := Real.cos φ • P.first.op + Real.sin φ • P.second.op
  skew x y := by
    change ⟪Real.cos φ • P.first.op x + Real.sin φ • P.second.op x, y⟫_ℝ =
      -⟪x, Real.cos φ • P.first.op y + Real.sin φ • P.second.op y⟫_ℝ
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_smul_right, P.first.skew, P.second.skew]
    simp only [conj_trivial]
    ring
  cube x := by
    have hs (y : SpinSpace N) : Real.cos φ • P.first.op (Real.cos φ • P.first.op y +
        Real.sin φ • P.second.op y) + Real.sin φ • P.second.op (Real.cos φ • P.first.op y +
        Real.sin φ • P.second.op y) = P.first.op (P.first.op y) := by
      simp only [map_add, map_smul, P.anti, P.square]
      have h : (Real.cos φ * Real.cos φ + Real.sin φ * Real.sin φ) • P.first.op (P.first.op y) =
          P.first.op (P.first.op y) := by
        rw [← sq, ← sq, Real.cos_sq_add_sin_sq, one_smul]
      refine Eq.trans ?_ h
      module
    change Real.cos φ • P.first.op (Real.cos φ • P.first.op (Real.cos φ • P.first.op x +
        Real.sin φ • P.second.op x) + Real.sin φ • P.second.op (Real.cos φ • P.first.op x +
        Real.sin φ • P.second.op x)) + Real.sin φ • P.second.op (Real.cos φ • P.first.op
        (Real.cos φ • P.first.op x + Real.sin φ • P.second.op x) + Real.sin φ • P.second.op
        (Real.cos φ • P.first.op x + Real.sin φ • P.second.op x)) = -(Real.cos φ • P.first.op x +
        Real.sin φ • P.second.op x)
    rw [hs, map_add, map_smul, map_smul, map_add, map_smul, map_smul, P.first.cube,
      ← P.square, P.second.cube]
    module

theorem mix_apply (φ : ℝ) (x : SpinSpace N) :
    (P.mix φ).op x = Real.cos φ • P.first.op x + Real.sin φ • P.second.op x := rfl

/-- The product of the two structures, which rotates one into the other. -/
def axis : Turn N where
  op := P.first.op.comp P.second.op
  skew x y := by
    change ⟪P.first.op (P.second.op x), y⟫_ℝ = -⟪x, P.first.op (P.second.op y)⟫_ℝ
    rw [P.first.skew, P.second.skew, P.anti, inner_neg_right, neg_neg]
  cube x := by
    change P.first.op (P.second.op (P.first.op (P.second.op (P.first.op (P.second.op x))))) =
      -P.first.op (P.second.op x)
    simp only [P.anti, map_neg, P.square, P.first.cube, neg_neg]

theorem first_second (x : SpinSpace N) : P.first.op (P.first.op (P.second.op x)) = -P.second.op x := by
  rw [← P.square, P.second.cube]

theorem axis_apply (x : SpinSpace N) : P.axis.op x = P.first.op (P.second.op x) := rfl

theorem axis_square (x : SpinSpace N) : P.axis.op (P.axis.op x) = P.first.op (P.first.op x) := by
  simp only [axis_apply, P.anti, P.square, P.first.cube, neg_neg]

theorem axis_first (x : SpinSpace N) : P.axis.op (P.first.op x) = P.second.op x := by
  rw [axis_apply, P.anti, map_neg, ← P.square, P.second.cube, neg_neg]

theorem axis_second (x : SpinSpace N) : P.axis.op (P.second.op x) = -P.first.op x := by
  rw [axis_apply, P.square, P.first.cube]

theorem first_axis (x : SpinSpace N) : P.first.op (P.axis.op x) = -P.second.op x := by
  rw [axis_apply, ← P.square, P.second.cube]

theorem second_axis (x : SpinSpace N) : P.second.op (P.axis.op x) = P.first.op x := by
  rw [axis_apply, P.anti, P.square, P.first.cube, neg_neg]

theorem first_rotate (φ : ℝ) (x : SpinSpace N) :
    P.first.op (P.axis.rotate (-(φ/2)) x) = P.axis.rotate (-(φ/2)) ((P.mix φ).op x) := by
  have h1 : Real.cos (φ/2) * Real.cos φ + Real.sin (φ/2) * Real.sin φ = Real.cos (φ/2) := by
    rw [← Real.cos_sub]
    rw [show φ/2 - φ = -(φ/2) by ring, Real.cos_neg]
  have h2 : Real.cos (φ/2) * Real.sin φ - Real.sin (φ/2) * Real.cos φ = Real.sin (φ/2) := by
    rw [mul_comm, mul_comm (Real.sin (φ/2)), ← Real.sin_sub]
    congr 1
    ring
  simp only [Turn.rotate, mix_apply, map_add, map_smul, map_neg,
    axis_first, axis_second, first_axis, second_axis, Real.cos_neg, Real.sin_neg]
  have e1 : P.first.op x + (1 - Real.cos (φ/2)) • -P.first.op x +
      -Real.sin (φ/2) • -P.second.op x =
      Real.cos (φ/2) • P.first.op x + Real.sin (φ/2) • P.second.op x := by module
  have e2 : Real.cos (φ/2) • P.first.op x + Real.sin (φ/2) • P.second.op x =
      (Real.cos (φ/2) * Real.cos φ + Real.sin (φ/2) * Real.sin φ) • P.first.op x +
        (Real.cos (φ/2) * Real.sin φ - Real.sin (φ/2) * Real.cos φ) • P.second.op x := by
    rw [h1, h2]
  rw [e1, e2]
  module

theorem mix_link (φ : ℝ) (t : ℂ) (x y : SpinSpace N) :
    (P.mix φ).link t x y =
      P.first.link t (P.axis.rotate (-(φ/2)) x) (P.axis.rotate (-(φ/2)) y) := by
  simp only [Turn.link, first_rotate, Turn.inner_rotate_rotate, sub_self, Turn.rotate_zero]

theorem mix_zero (x : SpinSpace N) : (P.mix 0).op x = P.first.op x := by
  rw [mix_apply, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]

end Pair

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
