module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Family
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The change of the centre of a mixed tensor from the conditional mean to a
fixed vector under a weighted law of the conditioning, non-gaussianity/positive/polynomial.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment

open Finset

open MeasureTheory ProbabilityTheory

/-- The Cauchy inequality for bounded functions. -/
theorem integral_mul_sq_le {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {f g : Y → ℝ} (hf : Bounded f) (hg : Bounded g) :
    (∫ y, f y * g y ∂μ) ^ 2 ≤ (∫ y, f y ^ 2 ∂μ) * ∫ y, g y ^ 2 ∂μ := by
  have h (x : ℝ) : 0 ≤ (∫ y, f y ^ 2 ∂μ) * (x * x) + (2 * ∫ y, f y * g y ∂μ) * x + ∫ y, g y ^ 2 ∂μ := by
    have e : ∫ y, (x * f y + g y) ^ 2 ∂μ =
        (∫ y, f y ^ 2 ∂μ) * (x * x) + (2 * ∫ y, f y * g y ∂μ) * x + ∫ y, g y ^ 2 ∂μ := by
      have p (y : Y) : (x * f y + g y) ^ 2 = x * x * f y ^ 2 + 2 * x * (f y * g y) + g y ^ 2 := by ring
      simp_rw [p]
      have b1 := (hf.pow 2).const_mul (x * x)
      have b2 := (hf.mul hg).const_mul (2 * x)
      rw [integral_add ((b1.add b2).integrable _) ((hg.pow 2).integrable _),
        integral_add (b1.integrable _) (b2.integrable _), integral_const_mul, integral_const_mul]
      ring
    rw [← e]
    exact integral_nonneg fun _ => sq_nonneg _
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

variable {S α β : Type} [MeasurableSpace S] [Fintype α] [Fintype β]

/-- The sum over all entries of a product in which some slots carry a fixed
vector, written with two independent samples. -/
theorem sum_entry_eq (μ μ' : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {d d' : S → α → ℝ} {F F' : S → β → ℝ} (hd : ∀ a, Bounded fun s => d s a)
    (hd' : ∀ a, Bounded fun s => d' s a) (hF : ∀ k, Bounded fun s => F s k)
    (hF' : ∀ k, Bounded fun s => F' s k) (y : α → ℝ) {c : ℕ} (A : Finset (Fin c)) :
    ∑ v : Fin c → α, ∑ k, (∏ i ∈ Aᶜ, y (v i)) * ((∫ s, (∏ i ∈ A, d s (v i)) * F s k ∂μ) *
        ∫ s, (∏ i ∈ A, d' s (v i)) * F' s k ∂μ') =
      (∑ a, y a) ^ #Aᶜ * ∫ z, (∑ a, d z.1 a * d' z.2 a) ^ #A * ∑ k, F z.1 k * F' z.2 k
        ∂μ.prod μ' := by
  classical
  have expand (x : α → ℝ) : ∑ v : Fin c → α, (∏ i ∈ Aᶜ, y (v i)) * ∏ i ∈ A, x (v i) =
      (∑ a, y a) ^ #Aᶜ * (∑ a, x a) ^ #A := by
    have e (v : Fin c → α) : (∏ i ∈ Aᶜ, y (v i)) * ∏ i ∈ A, x (v i) =
        ∏ i, if i ∈ A then x (v i) else y (v i) := by
      rw [mul_comm, ← prod_mul_prod_compl A fun i => if i ∈ A then x (v i) else y (v i)]
      congr 1
      · exact prod_congr rfl fun i hi => (ite_eq_left hi).symm
      · exact prod_congr rfl fun i hi => (ite_eq_right (mem_compl.1 hi)).symm
    simp_rw [e]
    have := prod_univ_sum (fun _ : Fin c => (univ : Finset α)) fun i a => if i ∈ A then x a else y a
    rw [Fintype.piFinset_univ] at this
    rw [← this, ← prod_mul_prod_compl A, mul_comm]
    congr 1
    · rw [← prod_const]
      exact prod_congr rfl fun i hi => sum_congr rfl fun a _ => ite_eq_right (mem_compl.1 hi)
    · rw [← prod_const]
      exact prod_congr rfl fun i hi => sum_congr rfl fun a _ => ite_eq_left hi
  have b (v : Fin c → α) (k : β) : Bounded fun s => (∏ i ∈ A, d s (v i)) * F s k :=
    (Bounded.prod _ fun i => hd (v i)).mul (hF k)
  have b' (v : Fin c → α) (k : β) : Bounded fun s => (∏ i ∈ A, d' s (v i)) * F' s k :=
    (Bounded.prod _ fun i => hd' (v i)).mul (hF' k)
  have bb (v : Fin c → α) (k : β) := (((b v k).comp (measurable_fst (β := S))).mul
    ((b' v k).comp (measurable_snd (α := S)))).const_mul (∏ i ∈ Aᶜ, y (v i))
  have e1 (v : Fin c → α) (k : β) : (∏ i ∈ Aᶜ, y (v i)) * ((∫ s, (∏ i ∈ A, d s (v i)) * F s k ∂μ) *
      ∫ s, (∏ i ∈ A, d' s (v i)) * F' s k ∂μ') = ∫ z, (∏ i ∈ Aᶜ, y (v i)) *
        ((∏ i ∈ A, d z.1 (v i)) * F z.1 k * ((∏ i ∈ A, d' z.2 (v i)) * F' z.2 k)) ∂μ.prod μ' := by
    rw [integral_const_mul, integral_prod_mul (fun s => (∏ i ∈ A, d s (v i)) * F s k)
      fun s => (∏ i ∈ A, d' s (v i)) * F' s k]
  simp_rw [e1]
  rw [← integral_const_mul, sum_congr rfl fun v _ =>
    (integral_finsetSum univ fun k _ => (bb v k).integrable (μ.prod μ')).symm,
    ← integral_finsetSum _ fun v _ => (Bounded.sum _ fun k => bb v k).integrable _]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  beta_reduce
  rw [← mul_assoc, ← expand fun a => d z.1 a * d' z.2 a, sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [prod_mul_distrib]; ring

/-- The triangle inequality for square sums. -/
theorem sqrt_sum_sq_le {I K : Type} [Fintype I] (s : Finset K) (f : K → I → ℝ) :
    Real.sqrt (∑ x, (∑ k ∈ s, f k x) ^ 2) ≤ ∑ k ∈ s, Real.sqrt (∑ x, f k x ^ 2) := by
  have h (g : I → ℝ) : Real.sqrt (∑ x, g x ^ 2) = ‖WithLp.toLp 2 g‖ := by
    rw [EuclideanSpace.norm_eq]; simp
  simp_rw [h]
  have := norm_sum_le s fun k => WithLp.toLp 2 (f k)
  refine le_trans (le_of_eq (congrArg _ ?_)) this
  ext x; simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment
end
