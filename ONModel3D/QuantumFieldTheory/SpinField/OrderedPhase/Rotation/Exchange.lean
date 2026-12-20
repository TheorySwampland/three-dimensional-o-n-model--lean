module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.GridLimit

/-! Spatial inversion about the midpoint of two lattice sites exchanges
the observed spins. Summing with the original test coefficients and
passing to the field limit exchanges the spin directions alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open Filter MeasureTheory
open Critical (RealTest)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState signedPermutation)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ : FieldLaw N}
  {R : ℕ → Scale}

theorem integral_site_exchange (hr : IsReflectionPositiveState ν.toMeasure)
    (A D : C(Spin N, ℝ)) (x y : Site) :
    (∫ σ, A (σ x) * D (σ y) ∂ν.toMeasure) = ∫ σ, D (σ x) * A (σ y) ∂ν.toMeasure := by
  have hinv : signedPermutation (Equiv.refl _) (fun _ => -1) = fun z => -z := by
    funext z i
    simp [signedPermutation]
  have hneg := hr.cubic (Equiv.refl _) (fun _ => -1) (fun _ => Or.inr rfl)
  rw [hinv] at hneg
  have hm : MeasurePreserving (fun σ : SpinConfiguration N => fun z => σ (x + y - z))
      ν.toMeasure ν.toMeasure := hneg.comp (hr.stationary (x + y))
  have hc : Continuous fun σ : SpinConfiguration N => A (σ x) * D (σ y) :=
    (A.continuous.comp (continuous_apply x)).mul (D.continuous.comp (continuous_apply y))
  have hi := integral_map hm.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq] at hi
  refine hi.trans (integral_congr_ae ?_)
  filter_upwards with σ
  rw [add_sub_cancel_left, add_sub_cancel_right, mul_comm]

theorem integral_sum_exchange (hr : IsReflectionPositiveState ν.toMeasure)
    (A D : C(Spin N, ℝ)) (S T : Finset Site) (c d : Site → ℝ) :
    (∫ σ, (∑ x ∈ S, c x * A (σ x)) * (∑ y ∈ T, d y * D (σ y)) ∂ν.toMeasure) =
      ∫ σ, (∑ x ∈ S, c x * D (σ x)) * (∑ y ∈ T, d y * A (σ y)) ∂ν.toMeasure := by
  have he (U V : C(Spin N, ℝ)) :
      (∫ σ, (∑ x ∈ S, c x * U (σ x)) * (∑ y ∈ T, d y * V (σ y)) ∂ν.toMeasure) =
        ∑ x ∈ S, ∑ y ∈ T, c x * d y * ∫ σ, U (σ x) * V (σ y) ∂ν.toMeasure := by
    have hi (x y : Site) :
        Integrable (fun σ => c x * d y * (U (σ x) * V (σ y))) ν.toMeasure :=
      (((U.continuous.comp (continuous_apply x)).mul (V.continuous.comp (continuous_apply y))
        ).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
    simp only [Finset.sum_mul_sum, mul_mul_mul_comm (c _) _ (d _)]
    rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ (fun y _ => hi x y)]
    simp only [integral_const_mul]
  simp only [he, integral_site_exchange hr A D]

theorem fluctuation_pair_exchange (hr : IsReflectionPositiveState ν.toMeasure)
    (b c : SpinSpace N) (r : Scale) (f g : RealTest)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    (∫ σ, fluctuation (magnetization ν) r σ (directionTest b f) *
      fluctuation (magnetization ν) r σ (directionTest c g) ∂ν.toMeasure) =
    ∫ σ, fluctuation (magnetization ν) r σ (directionTest c f) *
      fluctuation (magnetization ν) r σ (directionTest b g) ∂ν.toMeasure := by
  have he (a u v : ℝ) : a * u * (a * v) = a ^ 2 * (u * v) := by rw [sq, mul_mul_mul_comm]
  simp only [Spectral.fluctuation_direction_eq_sum ν _ r f hf,
    Spectral.fluctuation_direction_eq_sum ν _ r g hg, he, integral_const_mul]
  rw [integral_sum_exchange hr (Spectral.probe ν b) (Spectral.probe ν c)]

theorem field_pair_exchange (hr : IsReflectionPositiveState ν.toMeasure)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ)
    (b c : SpinSpace N) (f g : RealTest)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    (∫ ω, ω (directionTest b f) * ω (directionTest c g) ∂μ.toMeasure) =
      ∫ ω, ω (directionTest c f) * ω (directionTest b g) ∂μ.toMeasure :=
  tendsto_nhds_unique_of_eventuallyEq
    (tendsto_fluctuation_pair hl (directionTest b f) (directionTest c g))
    (tendsto_fluctuation_pair hl (directionTest c f) (directionTest b g))
    (Eventually.of_forall fun n => fluctuation_pair_exchange hr b c (R n) f g hf hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
