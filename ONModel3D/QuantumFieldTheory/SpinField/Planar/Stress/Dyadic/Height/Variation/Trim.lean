module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Match

/-! # Retained table variation under a true conditional TV bound

The tuple comparison and the two physical endpoints do not require
that the larger and smaller tables have the same designated root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Trim

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open Posterior NonGaussian

variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ}

theorem variation_le_tv (ν : Grid.Law) (e : J ↪ I)
    {T : Grid.Table I} {U : Grid.Table J}
    (hS : ∀ u, Measurable (T.signal u)) (hT : ∀ u, Measurable (U.signal u))
    (hW : ∀ j b c, Measurable (U.velocity j b c))
    (he : ∀ j c, U.signal (j,c) = T.signal (e j,c)) (i : Fin n → J) (b : Fin n → Axis)
    (hm : Cluster.tuple T.signal T.velocity (e ∘ i) b = Cluster.tuple U.signal U.velocity i b)
    {A B : Finset Site}
    (ha : DependsOn (Cluster.tuple U.signal U.velocity i b) (A : Set Site))
    (hb : ∀ j, j ∉ Set.range e → ∀ c, DependsOn (T.signal (j,c)) (B : Set Site)) :
    variation T U e ν i b ≤ Height.Endpoint.tv ν U.signal A B := by
  simp only [variation,Cluster.joint,hm]
  exact Height.Variation.projected ν e hS hT he (Cluster.measurable_tuple hT hW i b) ha hb

theorem mean_variation_tv {Ω : Type} [MeasurableSpace Ω]
    (π : Measure Ω) [IsFiniteMeasure π] (ν : Grid.Law) (e : J ↪ I)
    {T : Ω → Grid.Table I} {U : Ω → Grid.Table J} {M L : ℝ}
    (hT : Grid.MeasurablePlan M T) (hU : Grid.MeasurablePlan L U)
    (he : ∀ x j c, (U x).signal (j,c) = (T x).signal (e j,c))
    (i : Fin n → J) (b : Fin n → Axis)
    (hm : ∀ x, Cluster.tuple (T x).signal (T x).velocity (e ∘ i) b =
      Cluster.tuple (U x).signal (U x).velocity i b)
    {A B : Finset Site}
    (ha : ∀ x, DependsOn (Cluster.tuple (U x).signal (U x).velocity i b) (A : Set Site))
    (hb : ∀ x j, j ∉ Set.range e → ∀ c, DependsOn ((T x).signal (j,c)) (B : Set Site))
    {E : ℝ} (h : (∫ x, Height.Endpoint.tv ν (U x).signal A B ∂π) ≤ E) :
    (∫ x, variation (T x) (U x) e ν i b ∂π) ≤ E := by
  have hu := Height.Variation.tv_test ν (S := fun x => (U x).signal) hU.signal A B
  refine (integral_mono ((variation_test ν e hT hU i b).integrable π)
    (hu.integrable π) ?_).trans h
  exact fun x => variation_le_tv ν e (fixed_signal hT x) (fixed_signal hU x)
    (fixed_velocity hU x) (he x) i b (hm x) (ha x) (hb x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Trim
end
