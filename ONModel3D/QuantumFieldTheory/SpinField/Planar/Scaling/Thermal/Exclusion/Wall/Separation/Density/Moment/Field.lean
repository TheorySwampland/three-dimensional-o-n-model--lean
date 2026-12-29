module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Chart.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Chart.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Chart.Event

/-! Projection powers on the magnetic field of an actual realization.
Each lattice moment is finite before taking the scaling limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology
open Recovery.Block (Inside)
open Stress.Fixed (IsBoundedObservable)
open Chart (observe)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {ι : Type} {l : Filter ι} {j : ι → ℕ}
    {O : Set (Point 2)} {Z : ι → Reading} {k : ℕ} {f : Fin k → SpinTest 2} {C : ℝ}

theorem regular (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hf : ∀ i, Inside O (f i)) :
    Regular Q.toMeasure (observe f) := by
  refine ⟨(Chart.continuous_observe f).measurable,fun a n => ?_,fun a t => ?_⟩
  · simp_rw [Chart.scale_test]
    exact Chart.pow_square h hν hS hp _ (Chart.inside_sum hf a).1 n
  simp_rw [Chart.scale_test]
  exact Chart.exp_square h hν hS hp _ (Chart.inside_sum hf a).1 t

def observation (h : Realizes ν S p u Q) (f : Fin k → SpinTest 2) (m : ℕ) :=
  observe f ∘ Window.normalized h m

theorem continuous_observation (h : Realizes ν S p u Q) (hS : IsRawField S)
    (f : Fin k → SpinTest 2) (m : ℕ) : Continuous (observation h f m) :=
  (Chart.continuous_observe f).comp ((lattice_scaled hS (probeUnit ν S p)).continuous _)

theorem weighted_moment (h : Realizes ν S p u Q) (hS : IsRawField S)
    (f : Fin k → SpinTest 2) (m : ℕ) {X : Reading} (hx : IsBoundedObservable X)
    (s : Index k) :
    Integrable (fun σ => X σ * value (observation h f m) s σ) vacuum := by
  have hc : Continuous (value (observation h f m) s) := by
    have h₁ := continuous_observation h hS f m
    unfold value form
    fun_prop
  exact (hx.mul (.of_continuous hc)).integrable (StatisticalMechanics.PhaseDiagram.XY.freeState betaChi)

/-- Prescribed limits for powers of arbitrary projected exterior
magnetic readings, with a common quadratic estimate on finite sums. -/
def MomentsOn (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (O : Set (Point 2)) (Z : ι → Reading) (C : ℝ) : Prop :=
  ∀ k : ℕ, ∀ f : Fin k → SpinTest 2, (∀ i, Inside O (f i)) →
    ∃ m : Index k → ℝ, Gram Q.toMeasure (observe f) m C ∧
      ∀ s, Tendsto (fun w => ∫ σ, Z w σ * value (observation h f (j w)) s σ ∂vacuum)
        l (𝓝 (m s))

theorem MomentsOn.square (hm : MomentsOn h l j O Z C)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hj : Tendsto j l atTop) (hc : 0 ≤ C)
    (hz : ∀ w, IsBoundedObservable (Z w)) (hn : ∀ w σ, 0 ≤ Z w σ) :
    FiniteSquare h l j O Z C := by
  apply Chart.finite_square hν hS hj
  intro m f hf E he hs η hη
  obtain ⟨v,hv,ht⟩ := hm m f hf
  have hW (w) : Weight vacuum (Z w) :=
    ⟨(hz w).1,hn w,(hz w).integrable (StatisticalMechanics.PhaseDiagram.XY.freeState betaChi)⟩
  exact event_bound (regular h hν hS hp hf)
    (fun w => (continuous_observation h hS f (j w)).measurable)
    hW (fun w => weighted_moment h hS f (j w) (hz w)) hc hv ht he hs hη

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge
end
