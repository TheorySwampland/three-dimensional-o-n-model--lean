module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Far

/-! # Comparing rows with measurable moving spin windows

The public parameter can select any finite pair of spin sets. Its law
can include the position or the orientation as well as the heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Trim

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open NonGaussian Posterior

variable {Ω I J : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    {T : Ω → Grid.Table I} {U : Ω → Grid.Table J} {M L : ℝ} {n : ℕ}

private theorem selected_test {F : Finset Site → Finset Site → Ω → ℝ}
    (h : ∀ A B, Gap.Report.Test (F A B) 2)
    {A B : Ω → Finset Site} (hA : Measurable A) (hB : Measurable B) :
    Gap.Report.Test (fun x => F (A x) (B x) x) 2 := by
  have hm : Measurable fun p : (Finset Site × Finset Site) × Ω => F p.1.1 p.1.2 p.2 :=
    measurable_from_prod_countable_right fun q => (h q.1 q.2).1
  exact ⟨hm.comp ((hA.prodMk hB).prodMk measurable_id), fun x => (h (A x) (B x)).2 x⟩

theorem moving_test (ν : Grid.Law) (hT : Grid.MeasurablePlan M T)
    {A B : Ω → Finset Site} (hA : Measurable A) (hB : Measurable B) :
    Gap.Report.Test (fun x => Height.Endpoint.tv ν (T x).signal (A x) (B x)) 2 := by
  exact selected_test (F := fun C D x => Height.Endpoint.tv ν (T x).signal C D)
    (Height.Variation.tv_test ν (S := fun x => (T x).signal) hT.signal) hA hB

theorem moving_distance_tv (π : Measure Ω) [IsFiniteMeasure π] (ν : Grid.Law)
    (hT : Grid.MeasurablePlan M T) (i : Fin n → I) (b : Fin n → Axis) (k : Fin n)
    {A B : Ω → Finset Site} (hA : Measurable A) (hB : Measurable B)
    (ha : ∀ x, DependsOn (record (T x).signal (T x).velocity (i k) (b k)) (A x : Set Site))
    (hb : ∀ x l, l ≠ k →
      DependsOn (record (T x).signal (T x).velocity (i l) (b l)) (B x : Set Site))
    {E : ℝ} (h : (∫ x, Height.Endpoint.tv ν (T x).signal (A x) (B x) ∂π) ≤ E) :
    (∫ x, distance (T x) ν i b k ∂π) ≤ E := by
  refine (integral_mono ((distance_test ν hT i b k).integrable π)
    ((moving_test ν hT hA hB).integrable π) ?_).trans h
  exact fun x => Height.Endpoint.tuple_le_tv ν (fixed_signal hT x) (fixed_velocity hT x)
    i b k (ha x) (hb x)

theorem mean_distance_tv (π : Measure Ω) [IsFiniteMeasure π] (ν : Grid.Law)
    (hT : Grid.MeasurablePlan M T) (i : Fin n → I) (b : Fin n → Axis) (k : Fin n)
    {A B : Finset Site}
    (ha : ∀ x, DependsOn (record (T x).signal (T x).velocity (i k) (b k)) (A : Set Site))
    (hb : ∀ x l, l ≠ k →
      DependsOn (record (T x).signal (T x).velocity (i l) (b l)) (B : Set Site))
    {E : ℝ} (h : (∫ x, Height.Endpoint.tv ν (T x).signal A B ∂π) ≤ E) :
    (∫ x, distance (T x) ν i b k ∂π) ≤ E :=
  moving_distance_tv π ν hT i b k (A := fun _ => A) (B := fun _ => B)
    measurable_const measurable_const ha hb h

theorem moving_variation_tv (π : Measure Ω) [IsFiniteMeasure π] (ν : Grid.Law) (e : J ↪ I)
    (hT : Grid.MeasurablePlan M T) (hU : Grid.MeasurablePlan L U)
    (he : ∀ x j c, (U x).signal (j,c) = (T x).signal (e j,c))
    (i : Fin n → J) (b : Fin n → Axis)
    (hm : ∀ x, Cluster.tuple (T x).signal (T x).velocity (e ∘ i) b =
      Cluster.tuple (U x).signal (U x).velocity i b)
    {A B : Ω → Finset Site} (hA : Measurable A) (hB : Measurable B)
    (ha : ∀ x, DependsOn (Cluster.tuple (U x).signal (U x).velocity i b) (A x : Set Site))
    (hb : ∀ x j, j ∉ Set.range e → ∀ c, DependsOn ((T x).signal (j,c)) (B x : Set Site))
    {E : ℝ} (h : (∫ x, Height.Endpoint.tv ν (U x).signal (A x) (B x) ∂π) ≤ E) :
    (∫ x, variation (T x) (U x) e ν i b ∂π) ≤ E := by
  refine (integral_mono ((variation_test ν e hT hU i b).integrable π)
    ((moving_test ν hU hA hB).integrable π) ?_).trans h
  exact fun x => variation_le_tv ν e (fixed_signal hT x) (fixed_signal hU x)
    (fixed_velocity hU x) (he x) i b (hm x) (ha x) (hb x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Trim
end
