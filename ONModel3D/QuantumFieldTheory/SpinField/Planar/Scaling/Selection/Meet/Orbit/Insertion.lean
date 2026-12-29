module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Flat

/-! For the stationary alphabet chosen by the visit estimate, the
normalized Gibbs reading exists at all orders, on every regular test.
Its limit is determined by the root gradients of the potentials. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory NonGaussian Stress.Fixed
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Restart.Layer (gradient)

theorem graded {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Nonempty A] {m : ℕ} {K : Channel (width m) A} {q : Letters A}
      (hc : Mixing.Interior K) (hk : K.push q = q) (e : Estimates hk),
      Restart.Tagged.Visits ν δ hc q → ∀ (hh : Homogeneous q) {ι : Type*} [DecidableEq ι]
        (h : Row ι hk) (h₀ : h 0 = 0),
      ∃ T : (ι →₀ ℕ) → Module.End ℝ (regular hk),
        Approaches (finiteWeights e h h₀) cubes.box T ∧ T 0 = reverse e ∧
        (∀ d f, Close (fun n => read (finiteWeights e h h₀ n) (cubes.box n) f d)
          (fun _ => T d f)) ∧
        ∀ (v : Row ι hk) (v₀ : v 0 = 0), (∀ d, gradient hh e 0 (v d - h d) = 0) →
          Approaches (finiteWeights e v v₀) cubes.box T := by
  obtain ⟨δ,hδ,hs⟩ := from_visits hν
  refine ⟨δ,hδ,?_⟩
  intro A _ _ _ _ m K q hc hk e hv hh ι _ h h₀
  have he := hs hc hk e hv
  obtain ⟨T,hT,ht⟩ := he.approaches hh h₀
  refine ⟨T,hT,hT.start,ht,?_⟩
  intro v v₀ hz
  obtain ⟨U,hU,_⟩ := he.approaches hh v₀
  rwa [he.gradient_eq hh hz hT hU]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
