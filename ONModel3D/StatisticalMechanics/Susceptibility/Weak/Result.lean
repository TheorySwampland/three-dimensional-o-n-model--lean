module

public import ONModel3D.StatisticalMechanics.Susceptibility.Weak.Combine
public import ONModel3D.StatisticalMechanics.Susceptibility.Weak.Limit
public import ONModel3D.StatisticalMechanics.Susceptibility.Mass.Bound

/-! Derive the octave bound from the finite graph estimate and the time-window response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak

open Finset Filter
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (torusKernel fieldKernel)
open Window (level radius gradient)
open Torus (frame)
open scoped Topology

variable {N : ℕ+} {i j k l : Fin N} {D β h ε w v s B C : ℝ} {L : Side} {n a : ℕ}
open Response (volume form near far J tailSq shell cost)
open Annulus (width)
open Parameter (δ)

variable {A : ℝ}

theorem of_average (axes : Torus.Axes i j k l) (hβ : 0 < β)
    (hm : Annulus.Input β i j 2) (ha : Mass.Estimate N β) (hB : 0 < B)
    (hg : Response.Good N β B) : Tail.Octave β i j := by
  obtain ⟨C,hC,hc⟩ := Probe.of_average (N := N) (D := β) ha
  exact octave axes hβ hm (shell_bound hB hg hC hc)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak
end
