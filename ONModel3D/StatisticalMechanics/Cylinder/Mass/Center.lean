module

public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Rotation
import Mathlib.Tactic

/-! The central lattice cube has the same representatives before
and after changing the periods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass

open MeasureTheory Filter High
open Stiffness.Slab (torusKernel)
open LeeYang (mean prior)
open scoped Topology

variable {N L a b d B : ℕ+} {β ρ m h h₀ δ : ℝ} {j : Fin N}

open FixedCenter.Large (prismMap)
open Stiffness.Slab (lift)

def side (M : ℕ) [NeZero M] (L : ℕ+) : ℕ+ := ⟨M * L.val, Nat.mul_pos (NeZero.pos M) L.pos⟩

def bound (M : ℕ) [NeZero M] : ℕ+ := ⟨2*M, Nat.mul_pos (by decide) (NeZero.pos M)⟩

theorem side_twice (M : ℕ) [NeZero M] (L : ℕ+) :
    side M (2*L) = 2 * side M L :=
  Subtype.ext (show M * (2 * L.val) = 2 * (M * L.val) from mul_left_comm _ _ _)

theorem Near.mono {x : Site} (hx : Near L x) {w : ℕ+} (hw : L.val ≤ w.val) : Near w x :=
  fun i => (hx i).trans_le hw

theorem Near.project {x : Site} (hx : Near L x) (M : ℕ) [NeZero M] :
    lift (prismMap (M * L.val) L.val x) = x := by
  have ht : L.val ≤ M * L.val := Nat.le_mul_of_pos_left _ (NeZero.pos M)
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  funext i
  fin_cases i
  · change ((x 0 : ℤ) : ZMod (M * L.val)).valMinAbs = x 0
    exact (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, by omega, by omega⟩
  · change ((x 1 : ℤ) : ZMod L.val).valMinAbs = x 1
    exact (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, by omega, by omega⟩
  · change ((x 2 : ℤ) : ZMod L.val).valMinAbs = x 2
    exact (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, by omega, by omega⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass
end
