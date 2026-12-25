module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Reproduce

/-! Translation and reproduction of a whole group in one moment, deficit-mirror.md, L5.
The two stationary factors are allowed to read infinitely many sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

open MeasureTheory
open Cumulant.Model (IsFace)
open Table.Smooth (coefficient)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Source (Steep gain)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : Normal}
  {a b : ℤ} {F X Z : SpinConfiguration N → ℝ} {A M B : ℝ} {g K q : ℕ}

/-- The middle factor, translated by the whole vector `z`. -/
def translated (ν : ProbabilityMeasure (SpinConfiguration N)) (X F Z : SpinConfiguration N → ℝ)
    (z : Site) : ℝ := ∫ σ, X σ * (F (Cumulant.Model.move z σ) * Z σ) ∂ν.toMeasure

theorem move_zero (σ : SpinConfiguration N) : Cumulant.Model.move 0 σ = σ :=
  funext fun x => congrArg σ (add_zero x)

theorem translated_zero (ν : ProbabilityMeasure (SpinConfiguration N)) (X F Z : SpinConfiguration N → ℝ) :
    translated ν X F Z 0 = ∫ σ, X σ * (F σ * Z σ) ∂ν.toMeasure := by
  simp only [translated, move_zero]

theorem translated_integrable (ν : ProbabilityMeasure (SpinConfiguration N))
    (hX : Measurable X) (hA : ∀ σ, |X σ| ≤ A) (hF : Measurable F) (hM : ∀ σ, |F σ| ≤ M)
    (hZ : Measurable Z) (hB : ∀ σ, |Z σ| ≤ B) (z : Site) :
    Integrable (fun σ => X σ * (F (Cumulant.Model.move z σ) * Z σ)) ν.toMeasure := by
  refine Integrable.of_bound (hX.mul
    ((hF.comp (Cumulant.Model.continuous_move z).measurable).mul hZ)).aestronglyMeasurable
    (A * (M * B)) (.of_forall fun σ => ?_)
  rw [norm_mul, norm_mul]
  exact mul_le_mul (hA σ) (mul_le_mul (hM _) (hB σ) (abs_nonneg _) ((abs_nonneg _).trans (hM σ)))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans (hA σ))

/-- The error of replacing a single moment by its translated values. -/
theorem regenerate (hr : IsReflectionPositiveState ν.toMeasure) (hn : Steep ν n) (hab : a ≤ b)
    (hF : Measurable F) (hFd : DependsOn F {x | a ≤ n.ht x ∧ n.ht x ≤ b}) (hM : ∀ σ, |F σ| ≤ M)
    (hX : Measurable X) (hXd : DependsOn X {x | n.ht x ≤ a - g}) (hA : ∀ σ, |X σ| ≤ A)
    (hZ : Measurable Z) (hZd : DependsOn Z {x | b + g ≤ n.ht x}) (hB : ∀ σ, |Z σ| ≤ B)
    (hg : 0 < g) (hq : 0 < q) (hK : 0 < K) :
    |translated ν X F Z 0 - ∑ i ∈ range K, coefficient q K i *
      translated ν X F Z (step q i • ray)| ≤
        (1 + 2 * (K:ℝ)) * (gain * ((4 * q * K^2 : ℕ) : ℝ) / g) ^ K * (M * (A * B)) := by
  have h := Source.separated hr hn hab hF hFd hM hX hXd hA hZ hZd hB
    (remainder_cancels hq K) hK hg
  have hi := translated_integrable ν hX hA hF hM hZ hB
  have he (σ : SpinConfiguration N) :
      X σ * (Source.moved (4*q*K^2) (remainder q K) F σ * Z σ) =
      X σ * (F (Cumulant.Model.move 0 σ) * Z σ) -
        ∑ i ∈ range K, coefficient q K i * (X σ * (F (Cumulant.Model.move (step q i • ray) σ) * Z σ)) := by
    rw [moved_remainder, move_zero, sub_mul, mul_sub, sum_mul, mul_sum]
    exact congrArg _ (sum_congr rfl fun i _ => by ring)
  have hi' (i : ℕ) (_ : i ∈ range K) := (hi (step q i • ray)).const_mul (coefficient q K i)
  simp only [he] at h
  rw [integral_sub (hi 0) (integrable_finsetSum _ hi'), integral_finsetSum _ hi'] at h
  simpa only [integral_const_mul, translated] using h

/-- Bound the original value using bounds on only those translated values selected by
the spacing argument. -/
theorem regenerate_bound {f : Site → ℝ} {E L : ℝ} (hq : 0 < q) (hL : 0 ≤ L)
    (h : |f 0 - ∑ i ∈ range K, coefficient q K i * f (step q i • ray)| ≤ E)
    (hle : ∀ i ∈ range K, |f (step q i • ray)| ≤ L) :
    |f 0| ≤ E + 2 * K * L := by
  refine (sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub _ _).trans h)).trans
    (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans ?_))
  refine (sum_le_sum fun i hi => ?_).trans ((sum_mul _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_right (coefficient_mass hq K) hL))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hle i hi) (abs_nonneg _)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
