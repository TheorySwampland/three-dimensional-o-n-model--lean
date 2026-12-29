module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Chart.Comparison
import Mathlib.Tactic.Linarith

/-! The cost of the same local addition in two finite XY networks differs
by at most one uniform wall term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Chart

open StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds internal_mono)

variable {V E V' E' : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : Network V E} {G' : Network V' E'} {r : ℕ}

theorem compare (c : Chart G (4*r)) (c' : Chart G' (4*r)) (A : Finset E) (A' : Finset E')
    {D : Finset LatticeBond} (hr : 1 ≤ r) (hD : D ⊆ internalBonds (box (r+1)))
    (hA : c.Sealed A) (hA' : c'.Sealed A') (he : c.retained A = c'.retained A') {C : ℝ}
    (hC : Angle.UniformCross (box (4*r)) (box (r+1)) (cubeWall (4*r)) C) :
    |(G.value (c.add A D) - G.value A) - (G'.value (c'.add A' D) - G'.value A')| ≤ 2*C^2 := by
  have hDi : D ⊆ internalBonds (box (4*r)) :=
    hD.trans (internal_mono (Angle.box_le_box (by omega)))
  have hl := c.lower (center r) A hDi
  have hl' := c'.lower (center r) A' hDi
  have hu := c.upper A hr hD hA hC
  have hu' := c'.upper A' hr hD hA' hC
  have hc : c.change (center r) A D = c'.change (center r) A' D := by
    simp only [Chart.change, he]
  rw [abs_le]
  constructor <;> linarith only [hl,hl',hu,hu',hc]

/-- A common constant works across all finite networks, radii, and
lattice charts satisfying the same retained and added edge lists. -/
theorem uniform_compare (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {V E V' E' : Type}
        [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
        {G : Network V E} {G' : Network V' E'} {r : ℕ}
        (c : Chart G (4*r)) (c' : Chart G' (4*r)) (A : Finset E) (A' : Finset E')
        {D : Finset LatticeBond}, 1 ≤ r → D ⊆ internalBonds (box (r+1)) →
        c.Sealed A → c'.Sealed A' → c.retained A = c'.retained A' →
        |(G.value (c.add A D) - G.value A) - (G'.value (c'.add A' D) - G'.value A')| ≤ K := by
  obtain ⟨C,hC⟩ := wall_uniform ht
  refine ⟨2*C^2, mul_nonneg zero_le_two (sq_nonneg C), ?_⟩
  intro V E V' E' _ _ _ _ _ _ _ _ G G' r c c' A A' D hr hD hA hA' he
  exact c.compare c' A A' hr hD hA hA' he (hC r hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Chart
end
