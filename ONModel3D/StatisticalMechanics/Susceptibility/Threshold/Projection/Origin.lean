module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Peak
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Seed
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window.Result

/-! Support, positivity and starting moments on the same sequence
of windows as the dyadic maximum. Each moment order has its own bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection

open Filter QuantumFieldTheory.SpinField Critical Planar.Scaling Synchronous
open NonGaussian (betaChi)
open Orbit (window)
open Determinant (Initial)

variable {ν : State} {S : LatticeFamily} {f : RealTest} {s : ℕ → ℕ}

theorem window_initial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hpos : ∀ j, 0 < s j) (hs : Tendsto s atTop atTop) :
    (∀ᶠ i in atTop, DependsOn (window ν hS f (hpos i)) (box (s i) : Set Site)) ∧
    (∀ᶠ i in atTop, E ν (window ν hS f (hpos i)) = 0 ∧ Positive (window ν hS f (hpos i))) ∧
    Initial betaChi s (fun i => window ν hS f (hpos i)) := by
  refine ⟨?_,.of_forall fun i => ⟨Orbit.window_mean ν hS f (hpos i),
    Orbit.window_positive ν hS f (hpos i)⟩,?_⟩
  · filter_upwards [hs.eventually_ge_atTop 3] with j hj
    exact Orbit.window_local ν hS f (hpos j) hj
  intro p hp
  obtain ⟨C,_,hC⟩ := Window.start hν hS hf p (by omega)
  refine ⟨C,?_⟩
  filter_upwards [hs.eventually hC] with i hi
  exact hi (hpos i)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection
end
