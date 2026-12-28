module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.BandBound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Matching
import Mathlib.Order.Filter.Curry

/-! The exterior polynomial inequality controls the entire magnetic coincidence
band at fixed stress exclusion. Each component uses ordinary positive
magnetic moments in the given scaling limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open Critical.Interaction (Kernel)
open QFTInfra.Field.CorrelationFunction

variable {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {a : ℕ → Spacing}
    {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)} {W : Part → Width}
    {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

namespace ContactGrid

theorem band_sum_bound (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (b : Spacing)
    (k : ℕ) (W : Part → Width) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (j r : ℕ) (l : Fin n → Fin 2) (t : Fin 3 × Fin 3) {C δ : ℝ}
    (hm : ∀ X : Finset Site, ∑ x ∈ X, b.val ^ 3 * |A (position b x) t.1 t.2 / 2| ≤ C)
    (hδ : 0 ≤ δ)
    (h : ∀ x Y, |response ν Δ B z D b k W l t x Y (bandCoefficient b f l j r x)| < δ) :
    |gridSum b (testWeight f A (magneticBand n j r) l t)
      (word ν Δ B z D b k (slots W l t))| ≤ C * δ := by
  classical
  let X := (finite_position_support b hA.1).toFinset
  let Y := fun i => (finite_position_support b (hf i)).toFinset
  have hx (x) (h : x ∉ X) : A (position b x) = 0 := by
    by_contra hn
    exact h ((finite_position_support b hA.1).mem_toFinset.mpr hn)
  have hy (i y) (h : y ∉ Y i) : f i (position b y) = 0 := by
    by_contra hn
    exact h ((finite_position_support b (hf i)).mem_toFinset.mpr hn)
  rw [gridSum_term hx hy]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm X) hδ)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [band_center, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg b.property.le _)]
  exact mul_le_mul_of_nonneg_left (h x _).le
    (mul_nonneg (pow_nonneg b.property.le _) (abs_nonneg _))

theorem band_sum_tendsto (hν : HasPositiveSpinMoments ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hsep : Separated ν Δ B z D (correlations G) a)
    (hk : ∀ n (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
      G n (.inl ∘ l) y = K n l y)
    (ha : Vanishing a) (he : ExteriorComparison ν Δ B z D a W n)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (j : ℕ) (l : Fin n → Fin 2) (t : Fin 3 × Fin 3) :
    Tendsto (fun p : ℕ × ℕ =>
      gridSum (a p.2) (testWeight f A (magneticBand n j p.1) l t)
        (word ν Δ B z D (a p.2) p.2 (slots W l t))) (atTop.curry atTop) (𝓝 0) := by
  obtain ⟨C, hC, hm⟩ := tensor_mass_bound ha hA t
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  have hδ : 0 < ε / 2 / C := by positivity
  filter_upwards [band_response_small hν hS h hsep hk ha he hf j l t hδ] with r hr
  filter_upwards [hr] with k hq
  rw [Real.dist_eq, sub_zero]
  refine (band_sum_bound ν Δ B z D (a k) k W hf hA j r l t (hm k) hδ.le hq).trans_lt ?_
  rw [mul_div_cancel₀ _ hC.ne']
  exact half_lt_self hε

end ContactGrid

/-- At fixed center exclusion the magnetic coincidence band has vanishing mass. -/
theorem ContactGrid.ExteriorComparison.band (he : ContactGrid.ExteriorComparison ν Δ B z D a W n)
    (hν : HasPositiveSpinMoments ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hsep : Separated ν Δ B z D (correlations G) a)
    (hk : ∀ n (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
      G n (.inl ∘ l) y = K n l y)
    (ha : Vanishing a) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) :
    LatticeBand ν Δ B z D a W f A := by
  intro j ε hε
  have ht : Tendsto (fun p : ℕ × ℕ =>
      ContactGrid.lattice ν Δ B z D (a p.2) p.2 W f A (magneticBand n j p.1))
      (atTop.curry atTop) (𝓝 0) := by
    have ht := tendsto_finsetSum Finset.univ fun l _ => tendsto_finsetSum Finset.univ fun t _ =>
      ContactGrid.band_sum_tendsto hν hS h hsep hk ha he hf hA j l t
    simpa only [ContactGrid.lattice, Finset.sum_const_zero] using ht
  simpa only [Real.dist_eq, sub_zero] using
    eventually_curry_iff.mp (Metric.tendsto_nhds.mp ht ε hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
