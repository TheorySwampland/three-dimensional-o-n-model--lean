module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.UniqueMean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.MeanEnergy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BlockLimit

/-! Once the two mean energies agree, the free law is the orthogonal
average of the aligned law. Every aligned block mean therefore has the
same second moment as its free counterpart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ}

theorem pairAverage_eq_blockMoment {ν : ProbabilityMeasure (SpinConfiguration N)}
    (ht : IsTranslationInvariant ν) (S : Finset Site) :
    pairAverage (spinTwoPoint ν) S = Periodic.blockMoment S ν := by
  have he := integral_norm_sq_spin_sum ht S (fun _ => 1)
  simp only [one_mul,one_smul] at he
  rw [pairAverage,Periodic.blockMoment]
  simp only [Periodic.blockMean,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    integral_const_mul,he,div_eq_inv_mul]

theorem spinTwoPoint_average (μ : ProbabilityMeasure (SpinConfiguration N)) (x : Site) :
    spinTwoPoint (orthogonalAverage μ) x = spinTwoPoint μ x := by
  have he (g : SpinGroup N) :
      (∫ σ, ⟪(σ 0).val,(σ x).val⟫_ℝ ∂(rotateLaw (spinAction g) μ).toMeasure) =
        spinTwoPoint μ x := by
    rw [rotateLaw,ProbabilityMeasure.toMeasure_map,integral_map
      (rotateConfig _).measurable.aemeasurable (continuous_spin_inner N 0 x).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with σ
    exact (spinAction g).inner_map_map _ _
  rw [spinTwoPoint,orthogonalAverage,integral_mixture _ _ (continuous_spin_inner N 0 x)]
  simp only [he,integral_const,probReal_univ,one_smul]

theorem magnetization_sq_le_free_pairAverage (hβ : 0 < β)
    (he : meanBondSum (freeState β) = meanBondSum (plusState β))
    {S : Finset Site} (hs : S.Nonempty) :
    spontaneousMagnetization 2 β ^ 2 ≤ pairAverage (spinTwoPoint (freeState β)) S := by
  have hu := (uniqueIsotropic_iff_energy hβ).mpr he
  have hf := (uniqueIsotropic_iff_free_average hβ).mp hu
  rw [hf,funext (spinTwoPoint_average _),pairAverage_eq_blockMoment (plus_stationary hβ.le),
    ← plus_length hβ.le]
  exact Periodic.blockMoment_lower (plus_stationary hβ.le) S hs

theorem magnetization_zero_of_energy_of_liminf (hβ : 0 < β)
    (he : meanBondSum (freeState β) = meanBondSum (plusState β))
    (hg : liminf (fun r => pairAverage (spinTwoPoint (freeState β)) (box r)) atTop = 0) :
    spontaneousMagnetization 2 β = 0 := by
  have h := le_liminf_pairAverage
    (G := spinTwoPoint (freeState β)) (fun z => (le_abs_self _).trans (abs_spinTwoPoint_le_one _ z))
    (fun _ hs => magnetization_sq_le_free_pairAverage hβ he hs)
  rw [hg] at h
  exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
