module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Transfer.Converge
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Basic

/-! Linearity of the readings in the window, plateau/score.md after (4), and the
propagator of a boundary state as the charge of the shared definition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open scoped ComplexConjugate

variable {I : Type*} {N : ℕ+} [Countable I] {μ : Measure (I → Spin N)} [IsProbabilityMeasure μ]
  {i j : Fin N} {S : Finset I} {f : I → ℝ}

theorem corr_sum (T : Finset I) (g : I → ℝ) {F : I → (I → Spin N) → ℂ}
    (hF : ∀ x, Continuous (F x)) :
    corr μ (fun σ => ∑ x ∈ T, (g x : ℂ) * F x σ) = ∑ x ∈ T, g x * corr μ (F x) := by
  have hi (x : I) : Integrable (F x) μ :=
    (hF x).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [corr, integral_finsetSum _ fun x _ => (hi x).const_mul _, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_const_mul, Complex.re_ofReal_mul, corr]

/-- The response is the smeared propagator. -/
theorem reach_eq (x : I) : reach μ i j S f x = ∑ y ∈ S, f y * kernel μ i j x y := by
  have he (σ : I → Spin N) : coord i j (σ x) * conj (wave i j S f σ) =
      ∑ y ∈ S, (f y : ℂ) * (coord i j (σ x) * conj (coord i j (σ y))) := by
    simp only [wave, map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, mul_left_comm]
  simp only [reach, he]
  exact corr_sum S f fun y => by fun_prop

theorem level_eq : level μ i j S f = ∑ x ∈ S, f x * reach μ i j S f x := by
  have he (σ : I → Spin N) : wave i j S f σ * conj (wave i j S f σ) =
      ∑ x ∈ S, (f x : ℂ) * (coord i j (σ x) * conj (wave i j S f σ)) := by
    rw [show wave i j S f σ * conj (wave i j S f σ) =
      (∑ x ∈ S, (f x : ℂ) * coord i j (σ x)) * conj (wave i j S f σ) from rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  simp only [level, he]
  exact corr_sum S f fun x => by fun_prop

/-- The losses add up to the deficit. -/
theorem loss_sum : ∑ x ∈ S, f x * loss μ i j S f x = deficit μ i j S f := by
  have he (σ : I → Spin N) : wave i j S f σ ^ 2 * conj (wave i j S f σ) ^ 2 =
      ∑ x ∈ S, (f x : ℂ) * (coord i j (σ x) * wave i j S f σ * conj (wave i j S f σ) ^ 2) := by
    rw [show wave i j S f σ ^ 2 * conj (wave i j S f σ) ^ 2 =
      (∑ x ∈ S, (f x : ℂ) * coord i j (σ x)) * (wave i j S f σ * conj (wave i j S f σ) ^ 2) by
        rw [← mul_assoc, sq]; rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 := corr_sum (μ := μ) S f (F := fun x σ =>
    coord i j (σ x) * wave i j S f σ * conj (wave i j S f σ) ^ 2) fun x => by fun_prop
  simp only [loss, mul_sub, Finset.sum_sub_distrib, deficit, he, h2]
  rw [sq, Finset.sum_div]
  congr 1
  · conv_rhs => enter [2]; rw [level_eq]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

section State

variable {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The propagator of a stationary state. -/
theorem kernel_charge (h : IsTranslationInvariant ν) (x y : Site) :
    kernel ν.toMeasure i j x y = charge i j 1 ν (y - x) := by
  rw [← Growth.table_pair h]
  refine congrArg Complex.re (integral_congr_ae (.of_forall fun σ => ?_))
  simp [Growth.labels]

end State

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact
end
