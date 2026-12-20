module

public import ONModel3D.StatisticalMechanics.LayerBridge.Power
public import ONModel3D.StatisticalMechanics.Lateral.Move
public import ONModel3D.StatisticalMechanics.Prism.Spin
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation

/-! Translation of a free transfer block and its end patterns,
ising-ii/lateral.md, lines 46–55, and os/vector/surface.md, lines 44–52. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Prism Prism.Spectrum

variable {N : ℕ+} {β : ℝ} {B S : Finset Site}

theorem power_move (hβ : 0 ≤ β) (a : Site) (r : ℕ) (x y : Pattern N B) :
    power (spin N (move a B) hβ) r (movePattern N a B x) (movePattern N a B y) =
      power (spin N B hβ) r x y := by
  have hT (p q : Pattern N B) :
      (spin N (move a B) hβ).T (movePattern N a B p) (movePattern N a B q) =
        (spin N B hβ).T p q := by
    rw [spin_T, spin_T, kernel_prod, kernel_prod, ← Equiv.prod_comp (moveIndex a B)]
    simp only [movePattern_apply, endWeight, ContinuousMap.coe_mk, PhaseDiagram.XY.free_weight_move]
  induction r generalizing y with
  | zero => rw [power_zero, power_zero, hT]
  | succ r ih =>
    rw [power_succ, power_succ, Transfer.evolve_apply, Transfer.evolve_apply,
      spin_ρ, spin_ρ, ← integral_movePattern a B]
    simp only [hT, ih]

theorem cut_move (a : Site) (h : move a B ⊆ S) (σ : SpinConfiguration N) :
    cut h (fun i : ↥S => σ i.val) =
      movePattern N a B (fun i : ↥B => shift a σ i.val) := by
  funext j
  obtain ⟨i, rfl⟩ := (moveIndex a B).surjective j
  rw [movePattern_apply]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
