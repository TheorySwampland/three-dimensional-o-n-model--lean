module

public import ONModel3D.StatisticalMechanics.Susceptibility.Response.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Total

/-! Combine path estimates into the three-term response inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Response

open Finset Filter
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (torusKernel fieldKernel)
open Window (level radius gradient)
open Torus (frame)
open scoped Topology

variable {N : ℕ+} {i j k l : Fin N} {D β h ε w v s B C : ℝ} {L : Side} {n a : ℕ}

def Paths (N : ℕ+) (D : ℝ) : Prop :=
  ∀ (G : Torus.Data N D) (L : Side) (f : Cube L → ℝ), 0 ≤ f →
    Path.Budget (frame G L) f

theorem of_paths (hp : Paths N D) : ∃ B : ℝ, 0 < B ∧ Good N D B := by
  refine ⟨2 * Window.constant N D, mul_pos two_pos (Window.constant_pos N D), ?_⟩
  intro G L f φ H H' M U n hf hn hL hφ hH hH' hM hU hU0
  dsimp only
  rw [grad, mul_assoc 2]
  have hB := hp G L (fun x => f (x 0)) fun x => (hf (x 0)).1
  exact mul_le_mul_of_nonneg_left
    (Window.total_le G L hB hf hn hL hφ hH hH' hM hU hU0) two_pos.le

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Response
end
