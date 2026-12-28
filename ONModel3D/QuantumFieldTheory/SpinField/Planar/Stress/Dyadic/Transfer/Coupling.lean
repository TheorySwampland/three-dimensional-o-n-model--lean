module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Conditional

/-! Use the same hidden configuration in the two noisy tables. A
single bounded sign test pushes through both coupling projections, so
the joint law need not be disintegrated over that configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {I J Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ProbabilityMeasure Ω}
    {S : I × Fin 2 → Observable} {T : J × Fin 2 → Observable}
    {V : I → Axis → Fin 2 → Observable} {W : J → Axis → Fin 2 → Observable}
    {i : I} {j : J} {b : Axis}
    {q : Ω → SpinConfiguration 2 × (I × Fin 2 → ℝ)}
    {q' : Ω → SpinConfiguration 2 × (J × Fin 2 → ℝ)}

theorem noiseScore_pairing
    (hS : ∀ u, Measurable (S u)) (hV : ∀ k a u, Measurable (V k a u))
    (hi : ∀ u, Integrable (V i b u) ν.toMeasure)
    (hq : MeasurePreserving q ρ.toMeasure (ν.toMeasure.prod (Mesh.Grid.noise I)))
    {d : Observable} (hd : IsBoundedObservable d) :
    (∫ σ, noiseScore ν S V i b σ * d σ ∂ν.toMeasure) =
      ∫ w, sampledScore ν S V i b (q w) * d (q w).1 ∂ρ.toMeasure := by
  let F := fun p : SpinConfiguration 2 × (I × Fin 2 → ℝ) =>
    sampledScore ν S V i b p * d p.1
  obtain ⟨hm, D, hD⟩ := hd
  have ht : Integrable F (ν.toMeasure.prod (Mesh.Grid.noise I)) :=
    (sampledScore_zero hS hV hi).1.mul_bdd (hm.comp measurable_fst).aestronglyMeasurable
      (c := D) (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hD _)
  have he := integral_map hq.aemeasurable (f := F)
    (by rw [hq.map_eq]; exact ht.aestronglyMeasurable)
  rw [hq.map_eq, integral_prod _ ht] at he
  simp only [F, integral_mul_const] at he
  exact he

theorem noiseScore_gap_le_sampled
    (hS : ∀ u, Measurable (S u)) (hV : ∀ k a u, Measurable (V k a u))
    (hT : ∀ u, Measurable (T u)) (hW : ∀ k a u, Measurable (W k a u))
    (hi : ∀ u, Integrable (V i b u) ν.toMeasure)
    (hj : ∀ u, Integrable (W j b u) ν.toMeasure)
    (hq : MeasurePreserving q ρ.toMeasure (ν.toMeasure.prod (Mesh.Grid.noise I)))
    (hq' : MeasurePreserving q' ρ.toMeasure (ν.toMeasure.prod (Mesh.Grid.noise J)))
    (hsame : ∀ᵐ w ∂ρ.toMeasure, (q w).1 = (q' w).1) :
    (∫ σ, |noiseScore ν S V i b σ - noiseScore ν T W j b σ| ∂ν.toMeasure) ≤
      ∫ w, |sampledScore ν S V i b (q w) - sampledScore ν T W j b (q' w)| ∂ρ.toMeasure := by
  let X := noiseScore ν S V i b
  let Y := noiseScore ν T W j b
  let d : Observable := fun σ => if Y σ ≤ X σ then 1 else -1
  have hm : Measurable d := Measurable.ite
    (measurableSet_le (noiseScore_measurable ν hT hW j b) (noiseScore_measurable ν hS hV i b))
    measurable_const measurable_const
  have hu (σ) : |d σ| = 1 := by unfold d; split <;> simp
  have hd : IsBoundedObservable d := ⟨hm, 1, fun σ => (hu σ).le⟩
  have he (σ) : |X σ - Y σ| = X σ * d σ - Y σ * d σ := by
    rw [← sub_mul]
    unfold d
    split
    · rw [abs_of_nonneg (sub_nonneg.mpr (by assumption)), mul_one]
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge (by assumption))), mul_neg_one]
  let A := sampledScore ν S V i b ∘ q
  let B := sampledScore ν T W j b ∘ q'
  have hA : Integrable A ρ.toMeasure :=
    hq.integrable_comp_of_integrable (sampledScore_zero hS hV hi).1
  have hB : Integrable B ρ.toMeasure :=
    hq'.integrable_comp_of_integrable (sampledScore_zero hT hW hj).1
  have hAd := hA.mul_bdd (hm.comp hq.measurable.fst).aestronglyMeasurable (c := 1)
    (.of_forall fun w => by rw [Real.norm_eq_abs]; exact (hu _).le)
  have hBd := hB.mul_bdd (hm.comp hq'.measurable.fst).aestronglyMeasurable (c := 1)
    (.of_forall fun w => by rw [Real.norm_eq_abs]; exact (hu _).le)
  have hXd := (noiseScore_zero hS hV hi).1.mul_bdd hm.aestronglyMeasurable (c := 1)
    (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact (hu _).le)
  have hYd := (noiseScore_zero hT hW hj).1.mul_bdd hm.aestronglyMeasurable (c := 1)
    (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact (hu _).le)
  rw [integral_congr_ae (.of_forall he)]
  erw [integral_sub hXd hYd, noiseScore_pairing hS hV hi hq hd,
    noiseScore_pairing hT hW hj hq' hd, ← integral_sub hAd hBd]
  refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans (le_of_eq ?_))
  refine integral_congr_ae ?_
  filter_upwards [hsame] with w hw
  change |A w * d (q w).1 - B w * d (q' w).1| = |A w - B w|
  rw [hw, ← sub_mul, abs_mul, hu, mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
