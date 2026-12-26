module

public import ONModel3D.StatisticalMechanics.Cylinder.Excess.Definition
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Prism

/-! The only field-tail estimate used by the comparison at the upper endpoints.
The two transverse periods can independently be the short width or its double. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h ε : ℝ}

open Stiffness.Slab (torusKernel)

abbrev Torus (L b d : ℕ+) := ZMod L.val × ZMod b.val × ZMod d.val

def box (L b d : ℕ+) : Site →+ Torus L b d where
  toFun x := (x 0, x 1, x 2)
  map_zero' := by simp
  map_add' x y := by simp

def FieldTail {N : ℕ+} (j : Fin N) (β : ℝ) (s : ℕ+ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ+ in Shape.widths,
    ∀ b d : ℕ+, (b = L ∨ b = 2*L) → (d = L ∨ d = 2*L) →
    ∀ z : Torus L b d, L.val ≤ 3*z.1.valMinAbs.natAbs →
      (L.val:ℝ)^4 * torusKernel 0 j β (s L) (box L b d) z ≤ ε

def Tail (N : ℕ+) (β ρ m δ : ℝ) : Prop :=
  ∃ j : Fin N, j ≠ 0 ∧ ∀ c : ℝ, 0 < c →
    FieldTail j β (fun L => Shape.field L ρ m (c * Excess.upper δ L))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
