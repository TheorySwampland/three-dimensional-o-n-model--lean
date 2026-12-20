module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
public import NonzeroQFT.Hermite

/-! A measurable Hermite encoding and a continuous left inverse almost
surely for every cutoff. Retaining both maps lets different coordinates
share a single probability law on the product of the metric carriers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Set
open scoped ENNReal NNReal
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (TemperedField RadiusCube hermiteBasis hermiteCoeff hermiteExpansion hermiteCoeff_decay
   hermiteBasis_growth coordinateEnergy measurable_coordinateEnergy radiusCubeEncode
   measurable_radiusCubeEncode radiusCubeRealize radiusCubeRealize_encode
   cutoffRealizationOfRadiusCube lintegral_coordinateEnergy_le_of_secondMoments
   summable_sqrt_poly_div HasSummableSeminormBound)

/-- A family of scalar laws with a uniform covariance bound admits one
encoding. Recovery is pointwise almost everywhere for each input law,
which preserves couplings when the encoding is used on each component. -/
theorem exists_hermite_encoding (ρ : ℕ → ProbabilityMeasure TemperedField)
    (p : Seminorm ℝ RealTest) (hp : Continuous p) (A : ℝ) (hA : 0 ≤ A)
    (hint : ∀ j (f : RealTest), Integrable (fun u : TemperedField => (u f)^2) (ρ j).toMeasure)
    (hcov : ∀ j (f : RealTest), (∫ u, (u f)^2 ∂(ρ j).toMeasure) ≤ A * (p f)^2) :
    ∃ (enc : TemperedField → RadiusCube) (r : C(RadiusCube, TemperedField)),
      Measurable enc ∧ (∀ j, r ∘ enc =ᵐ[(ρ j).toMeasure] id) ∧
      IsTightMeasureSet (range fun j => Measure.map enc (ρ j).toMeasure) := by
  obtain ⟨C,d,_,hg⟩ := hermiteBasis_growth p hp
  let B (n : ℕ) := A * C^2 * (1 + (n : ℝ)) ^ (d * 2)
  let b (n : ℕ) := (1 + (n : ℝ)) ^ (d * 2 + 2)
  have hb (n : ℕ) : 0 < b n := by unfold b; positivity
  have hs : Summable (fun n => Real.sqrt (B n) / b n) :=
    summable_sqrt_poly_div _ (mul_nonneg hA (sq_nonneg C)) _
  have hm (j n : ℕ) : (∫ u, (u (hermiteBasis n)) ^ 2 ∂(ρ j).toMeasure) ≤ B n := by
    refine (hcov j (hermiteBasis n)).trans ?_
    unfold B
    rw [pow_mul, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg p _) (hg n) 2) hA
  let E := coordinateEnergy hermiteBasis b
  have hE := measurable_coordinateEnergy hermiteBasis b
  have hmean (j : ℕ) : (∫⁻ u, E u ∂(ρ j).toMeasure) ≤
      ENNReal.ofReal (∑' n, Real.sqrt (B n) / b n) :=
    lintegral_coordinateEnergy_le_of_secondMoments (laws := ρ) (e := hermiteBasis) hb hs
      (fun k n => hint k (hermiteBasis n)) hm j
  let enc := radiusCubeEncode hermiteBasis b E
  have henc : Measurable enc := measurable_radiusCubeEncode _ _ hE
  have hc : HasSummableSeminormBound (fun n => b n • hermiteCoeff n) :=
    hermiteCoeff_decay (d * 2 + 2)
  let r := radiusCubeRealize _ hc
  have hr (j : ℕ) : r ∘ enc =ᵐ[(ρ j).toMeasure] id := by
    filter_upwards [ae_lt_top hE ((hmean j).trans_lt ENNReal.ofReal_lt_top).ne] with u hu
    exact radiusCubeRealize_encode _ _ hb hermiteExpansion hc u hu.ne
  let R := cutoffRealizationOfRadiusCube ρ enc henc r hr
    (∑' n, Real.sqrt (B n) / b n).toNNReal (fun j =>
      (lintegral_mono (fun u => ENNReal.coe_toNNReal_le_self (a := E u))).trans (hmean j))
  refine ⟨enc, r, henc, hr, R.isTight.subset ?_⟩
  rintro _ ⟨j, rfl⟩
  exact ⟨R.cutoff j, mem_range_self j, rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
