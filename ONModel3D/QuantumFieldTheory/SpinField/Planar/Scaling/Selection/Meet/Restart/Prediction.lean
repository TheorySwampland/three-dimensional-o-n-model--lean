module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Approach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Prediction

/-! Strict contraction for the reverse update recovered from a
single conformal cluster of the XY magnetic law. The inputs are
the limiting word probabilities of the forward restart and a
free-box test on actual finite lattice readers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart

open Reference Reading Reading.Orbit MeasureTheory Filter NonGaussian Stress Critical
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ}

theorem prediction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
      [MeasurableSpace A] [BorelSpace A] [Nonempty A]
      {r : ℕ} {K : Channel (width r) A} {U : Reader A} {T : Table A}
      (hc : Mixing.Interior K) (hU : Tight U), Regular U →
      (∀ V x, Tendsto (fun n => entries (K.push^[n] (U.sensor.draw μ)) V x)
        atTop (𝓝 (T V x))) →
      Small ν hS p μ hc hU δ →
      ∃ (q : Letters A) (hq : Stationary K T q) (e : Estimates hq.fixed), ∀ m : ℕ,
        let P := e.prediction m
        ‖P.posterior.comp (Coupling.remove P.tests.mass P.average)‖ < 1 := by
  obtain ⟨δ,hδ,h⟩ := Terminal.prediction hν hS hμ hΔ
  refine ⟨δ,hδ,?_⟩
  intro A _ _ _ _ _ _ r K U T hc hU hu he hs
  obtain ⟨q,hq,_⟩ := K.stationary_of_iterate (homogeneous hΔ U) he
  rw [← hq.table] at he
  exact ⟨q,hq,h hc hq.fixed hU.local he (hs.visits hν hS hp hμ hu he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart
