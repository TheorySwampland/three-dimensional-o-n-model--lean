module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Polarization.Scalar

/-! Polarize each sign separately. Outside the two finite sums, only
powers of magnetic observations on nonnegative sums of tests occur. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Polarization

open Critical MeasureTheory

variable {k : ℕ} {μ : FieldLaw 2}

theorem reindex {M : Type} [AddCommMonoid M] (s : Finset (Fin k)) (a : Fin k → M) :
    (∑ j : Fin s.card, a (s.equivFin.symm j).val) = ∑ i ∈ s, a i :=
  (s.equivFin.symm.sum_comp (fun u => a u.val)).trans (Finset.sum_coe_sort s a)

private theorem magnetic_subset (ω : Field 2) (f : Fin k → RealTest) (s : Finset (Fin k)) :
    magnetic ω (∑ i ∈ s, f i) = ∑ i ∈ s, magnetic ω (f i) := by
  rw [← reindex s f, magnetic_sum, ← reindex s (fun i => magnetic ω (f i))]

private theorem expand_word (ω : Field 2) (f : Fin k → RealTest) :
    (∏ i, magnetic ω (f i)) =
      ∑ s : Finset (Fin k), coefficient s * magnetic ω (∑ i ∈ sᶜ, f i)^k := by
  simp only [magnetic_subset]
  exact (product (fun i => magnetic ω (f i))).symm

theorem moment_expand (hi : HasProducts μ) (f g : Fin k → RealTest) :
    moment μ (List.ofFn f) (List.ofFn g) =
      ∑ s : Finset (Fin k), ∑ t : Finset (Fin k),
        coefficient s * starRingEnd ℂ (coefficient t) *
          moment μ (List.replicate k (∑ i ∈ sᶜ, f i)) (List.replicate k (∑ i ∈ tᶜ, g i)) := by
  let W (s t : Finset (Fin k)) (ω : Field 2) :=
    coefficient s * starRingEnd ℂ (coefficient t) *
      (magnetic ω (∑ i ∈ sᶜ, f i)^k * starRingEnd ℂ (magnetic ω (∑ i ∈ tᶜ, g i)^k))
  have hW (s t : Finset (Fin k)) : Integrable (W s t) μ.toMeasure := by
    have hw := integrable_word hi (List.replicate k (∑ i ∈ sᶜ, f i))
      (List.replicate k (∑ i ∈ tᶜ, g i))
    simp only [List.map_replicate, List.prod_replicate] at hw
    exact hw.const_mul _
  have he (ω : Field 2) : (∏ i, magnetic ω (f i)) * starRingEnd ℂ (∏ j, magnetic ω (g j)) =
      ∑ s, ∑ t, W s t ω := by
    rw [expand_word, expand_word, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul]
    exact mul_mul_mul_comm _ _ _ _
  rw [moment_ofFn]
  simp only [he]
  rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ (fun t _ => hW s t))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ (fun t _ => hW s t)]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [W, integral_const_mul, moment, List.map_replicate, List.prod_replicate]

theorem scale_repeat (μ : FieldLaw 2) (k : ℕ) (u v : ℝ) (f g : RealTest) :
    moment μ (List.replicate k (u • f)) (List.replicate k (v • g)) =
      (u : ℂ) ^ k * (v : ℂ) ^ k * moment μ (List.replicate k f) (List.replicate k g) := by
  rw [moment, moment, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [List.map_replicate, List.prod_replicate, magnetic_smul_test, mul_pow, map_mul,
    map_pow, Complex.conj_ofReal]
  exact mul_mul_mul_comm _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Polarization
