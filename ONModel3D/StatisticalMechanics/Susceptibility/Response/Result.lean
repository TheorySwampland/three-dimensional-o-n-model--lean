module

public import ONModel3D.StatisticalMechanics.Susceptibility.Response.Path
public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Bound

/-! The time-window response estimate on the original spin law. -/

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

theorem budget {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (A : Frame N V E D) {f : V → ℝ} (hf : 0 ≤ f) : Path.Budget A f :=
  ⟨Path.polar_le A hf,Path.cost_le A hf⟩

theorem bound (N : ℕ+) (D : ℝ) : ∃ B : ℝ, 0 < B ∧ Good N D B :=
  of_paths fun _ _ _ hf => budget _ hf

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Response
end
