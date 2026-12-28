module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Reflection
import Mathlib.Tactic.Module

/-! Exact derivatives of the reflected translation along the two
coordinate circles through the north pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle

open QFTInfra.Foundation QFTInfra.CFT Stress.Geometry
open Real Filter Matrix
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P K : Fin 3 → Point 2 → E} {r : ℝ} {a b : Fin 3}

theorem Lowering.north_deriv (hl : Lowering P K r) (hp : ∀ i, Regular (P i)) (ha : 0 ≠ a) :
    first (K 0) (e 0) (e a) =
      r ^ 2 • (first (P 0) (e 0) (e a) + (2 : ℝ) • P a (e 0)) ∧
    second (K 0) (e 0) (e a) = r ^ 2 •
      (second (P 0) (e 0) (e a) + (-4 : ℝ) • P 0 (e 0) +
        (4 : ℝ) • first (P a) (e 0) (e a)) := by
  have h₀ := (hp 0).jet (pair_e ha)
  have h₁ := (hp a).jet (pair_e ha)
  have hj := (h₀.cos.add h₁.sin).const_smul (r ^ 2)
  exact ⟨by rw [first, hl.arc_north ha]; exact hj.velocity,
    by rw [second, hl.arc_north ha]; exact hj.acceleration⟩

theorem Lowering.side_deriv (hl : Lowering P K r) (hp : ∀ i, Regular (P i)) (ha : 0 ≠ a) :
    first (K a) (e 0) (e a) =
      r ^ 2 • ((2 : ℝ) • P 0 (e 0) - first (P a) (e 0) (e a)) ∧
    second (K a) (e 0) (e a) = r ^ 2 •
      ((4 : ℝ) • first (P 0) (e 0) (e a) -
        (second (P a) (e 0) (e a) + (-4 : ℝ) • P a (e 0))) := by
  have h₀ := (hp 0).jet (pair_e ha)
  have h₁ := (hp a).jet (pair_e ha)
  have hj := (h₀.sin.sub h₁.cos).const_smul (r ^ 2)
  exact ⟨by rw [first, hl.arc_side ha]; exact hj.velocity,
    by rw [second, hl.arc_side ha]; exact hj.acceleration⟩

theorem Lowering.perp_deriv (hl : Lowering P K r) (hp : ∀ i, Regular (P i))
    (ha : 0 ≠ a) (hb : 0 ≠ b) (hab : a ≠ b) :
    first (K b) (e 0) (e a) = (-r ^ 2) • first (P b) (e 0) (e a) ∧
    second (K b) (e 0) (e a) = (-r ^ 2) • second (P b) (e 0) (e a) := by
  have hj := ((hp b).jet (pair_e ha)).const_smul (-r ^ 2)
  exact ⟨by rw [first, hl.arc_perp ha hb hab]; exact hj.velocity,
    by rw [second, hl.arc_perp ha hb hab]; exact hj.acceleration⟩

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L Q : Fin 3 → Point 2 → H}

theorem Lowering.north_trace (hl : Lowering L Q r) (hp : ∀ i, Regular (L i)) :
    test (Q 0) 0 = r ^ 2 • (test (L 0) 0 + (8 / 3 : ℝ) • L 0 (e 0) +
      ((-4 / 3 : ℝ) • test (L 1) 1 + (-4 / 3 : ℝ) • test (L 2) 2)) := by
  rw [test_zero, test_zero, trace, trace, test_one, test_two,
    (hl.north_deriv hp (by decide : (0 : Fin 3) ≠ 1)).2,
    (hl.north_deriv hp (by decide : (0 : Fin 3) ≠ 2)).2]
  module

theorem Lowering.side_trace (hl : Lowering L Q r) (hp : ∀ i, Regular (L i))
    (ha : 0 ≠ a) :
    test (Q a) 0 = r ^ 2 • (-test (L a) 0 + (-4 / 3 : ℝ) • L a (e 0) +
      (-4 / 3 : ℝ) • test (L 0) a) := by
  rw [test_zero, test_zero, trace, trace]
  have hcases : a = 1 ∨ a = 2 := by omega
  rcases hcases with rfl | rfl
  · rw [test_one, (hl.side_deriv hp (by decide : (0 : Fin 3) ≠ 1)).2,
      (hl.perp_deriv hp (by decide : (0 : Fin 3) ≠ 2)
        (by decide : (0 : Fin 3) ≠ 1) (by decide)).2]
    module
  · rw [test_two, (hl.side_deriv hp (by decide : (0 : Fin 3) ≠ 2)).2,
      (hl.perp_deriv hp (by decide : (0 : Fin 3) ≠ 1)
        (by decide : (0 : Fin 3) ≠ 2) (by decide)).2]
    module

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle
end
