module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Result

/-! # From true spin variation to the elementary score distances

The score law is a measurable image of one record of the two signals
and velocities. The color labels and the two realized output values
are unchanged when the row is retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Chain.Table

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law} {r : ℕ}
    {S : I × Fin 2 → Observable} {V : I → Axis → Fin 2 → Observable}
    {T : J × Fin 2 → Observable} {W : J → Axis → Fin 2 → Observable}

theorem score_image (ν : Grid.Law)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (i : I) (b : Axis) (p : Source I) :
    scoreLaw ν S V i b p = (image ν S (output S p) (record S V i b)).map
      (readScore fun c => output S p (i,c)) := by
  unfold image
  rw [Measure.map_map (measurable_readScore _) (measurable_record hS hV i b)]
  rfl

theorem score_le (ν μ : Grid.Law)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (hT : ∀ u, Measurable (T u)) (hW : ∀ i b j, Measurable (W i b j))
    (i : I) (j : J) (b : Axis) (p : Source I) (q : Source J)
    (he : ∀ c, output S p (i,c) = output T q (j,c)) :
    tvDist (scoreLaw ν S V i b p) (scoreLaw μ T W j b q) ≤
      tvDist (image ν S (output S p) (record S V i b))
        (image μ T (output T q) (record T W j b)) := by
  have := image_probability ν hS (output S p) (measurable_record hS hV i b)
  have := image_probability μ hT (output T q) (measurable_record hT hW j b)
  rw [score_image ν hS hV i b p,score_image μ hT hW j b q,
    show (fun c => output S p (i,c)) = (fun c => output T q (j,c)) from funext he]
  exact tvDist_map_le _ _ (measurable_readScore _)

theorem boundary_le (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (hs : ∀ u, DependsOn (S u) (box r : Set Site)) (i : I) (b : Axis)
    (hv : ∀ c, DependsOn (V i b c) (box r : Set Site)) {A : Finset Site}
    (ha : ∀ c, DependsOn (S (i,c)) (A : Set Site))
    (ht : ∀ c, DependsOn (V i b c) (A : Set Site)) :
    boundaryDistance ν r S V i b ≤ Endpoint.tv ν S A (cubeWall r) := by
  let κ := baseRecords ν hS hV i b
  let η := boundaryRecords (box (r-1)) hS hV i b
  have hm := measurable_record hS hV i b
  have : IsMarkovKernel κ := ⟨fun p => image_probability ν hS (output S p) hm⟩
  have : IsMarkovKernel η := ⟨fun p => image_probability (prior r p.1) hS (output S p) hm⟩
  have hu := Gap.Report.variation_test κ η
  refine (integral_mono_of_nonneg (.of_forall fun _ => tvDist_nonneg)
    (hu.integrable (ν.toMeasure.prod (Grid.noise I))) ?_).trans ?_
  · exact Filter.Eventually.of_forall fun p =>
      score_le ν (prior r p.1) hS hV hS hV i i b p p (fun _ => rfl)
  · exact boundary_projected hν hr hS hs hm
      (Endpoint.record_depends (fun c => hs (i,c)) hv) (Endpoint.record_depends ha ht)

theorem erase_le (ν : Grid.Law) (e : Option J ≃ I)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (hT : ∀ u, Measurable (T u)) (hW : ∀ i b j, Measurable (W i b j))
    (he : ∀ j c, T (j,c) = S (e (some j),c)) (j : J) (b : Axis)
    (hh : ∀ c, W j b c = V (e (some j)) b c)
    {A B : Finset Site} (ha : ∀ c, DependsOn (T (j,c)) (A : Set Site))
    (ht : ∀ c, DependsOn (W j b c) (A : Set Site))
    (hb : ∀ c, DependsOn (S (e none,c)) (B : Set Site)) :
    eraseDistance ν e S V T W j b ≤ Endpoint.tv ν T A B := by
  let κ := baseRecords ν hS hV (e (some j)) b
  let η := retainedRecords ν e hT hW j b
  have hm := measurable_record hT hW j b
  have : IsMarkovKernel κ := ⟨fun p => image_probability ν hS (output S p)
    (measurable_record hS hV (e (some j)) b)⟩
  have : IsMarkovKernel η := ⟨fun p => image_probability ν hT (output T (omitReport e p)) hm⟩
  have hu := Gap.Report.variation_test κ η
  let u : J ↪ I := ⟨fun j => e (some j), fun _ _ h => Option.some.inj (e.injective h)⟩
  have hrest (i : I) (hi : i ∉ Set.range u) (c) : DependsOn (S (i,c)) (B : Set Site) := by
    obtain ⟨_ | l,rfl⟩ := e.surjective i
    · exact hb c
    exact (hi ⟨l,rfl⟩).elim
  have hf : record S V (e (some j)) b = record T W j b := by
    funext σ c
    simp only [record,he,hh]
  have hu' : (∫ p, tvDist (κ p) (η p) ∂ν.toMeasure.prod (Grid.noise I)) ≤ Endpoint.tv ν T A B := by
    change (∫ p, tvDist (image ν S (output S p) (record S V (e (some j)) b))
      (image ν T (output T (omitReport e p)) (record T W j b))
        ∂ν.toMeasure.prod (Grid.noise I)) ≤ _
    rw [hf]
    exact projected ν u hS hT he hm (Endpoint.record_depends ha ht) hrest
  refine (integral_mono_of_nonneg (.of_forall fun _ => tvDist_nonneg)
    (hu.integrable (ν.toMeasure.prod (Grid.noise I))) ?_).trans hu'
  exact Filter.Eventually.of_forall fun p =>
    score_le ν ν hS hV hT hW (e (some j)) j b p (omitReport e p) (fun c => by
      simp only [output,he]
      rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation
end
