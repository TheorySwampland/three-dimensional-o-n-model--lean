module

public import ONModel3D.StatisticalMechanics.LeeYang.Potential

/-! Read the real linear field and the sum of projection squares from
the complex signal, continuity/cone-source.md, lines 69–83 and 102–113. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

variable {I : Type*} {N : ℕ+} {a : Fin N} {c : Fin N → ℝ} {f : I → ℝ}

theorem continuous_bias (i : I) (j : Fin N) : Continuous (bias i j) :=
  (EuclideanSpace.proj j).continuous.comp (continuous_subtypeVal.comp (continuous_apply i))

theorem directions_spatial (a : Fin N) (hf : ∀ i, 0 ≤ f i) (hc : ∀ j, |c j| ≤ 1) :
    directions (beam f a) (spatial a f c) ⊆ causal I a := by
  refine causal_directions (c := fun j => if j = a then 0 else c j) hf (ite_eq_left rfl) ?_
  intro j
  split
  · simp
  · exact hc j

variable [Fintype I]

theorem continuous_projection (f : I → ℝ) (j : Fin N) : Continuous (projection f j) :=
  continuous_finsetSum _ fun i _ => (continuous_bias i j).const_mul (f i)

theorem continuous_energy (f : I → ℝ) (c : Fin N → ℝ) : Continuous (energy f c) :=
  continuous_finsetSum _ fun j _ => ((continuous_projection f j).const_mul (c j)).pow 2

theorem continuous_linearField (a : Fin N) (h : I → Fin N → ℝ) :
    Continuous (linearField a h) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_bias i j).const_mul (h i j)

theorem signal_coeffField (a : Fin N) (h : I → Fin N → ℝ) (σ : I → Spin N) :
    signal a (coeffField a h) σ = (linearField a h σ : ℂ) := by
  rw [signal_eq_sum, Fintype.sum_prod_type, linearField, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), Complex.ofReal_sum]
  simp only [coeffField, ite_true, Complex.ofReal_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [spinChar, phase, (Finset.mem_erase.mp hj).1]

theorem signal_projection (a : Fin N) (f : I → ℝ) (j : Fin N) (σ : I → Spin N) :
    signal a (beam f j) σ = phase a j * (projection f j σ : ℂ) := by
  simp only [signal_beam, projection, Complex.ofReal_sum, Complex.ofReal_mul]

theorem gain_spatial (ha : c a = 1) (f : I → ℝ) (σ : I → Spin N) :
    gain a (beam f a) (spatial a f c) σ = (energy f c σ : ℂ) := by
  have he : (∑ j ∈ Finset.univ.erase a, signal a (spatial a f c j) σ ^ 2) =
      ∑ j ∈ Finset.univ.erase a, ((c j * projection f j σ : ℝ) : ℂ) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [spatial, signal_smul, signal_projection, phase, (Finset.mem_erase.mp hj).1]
  rw [gain, energy, ← Finset.sum_erase_add _ _ (Finset.mem_univ a), he,
    ← Finset.sum_erase_add _ (fun j => (c j * projection f j σ)^2) (Finset.mem_univ a),
    Complex.ofReal_add, Complex.ofReal_sum]
  simp only [spatial, signal_smul, signal_projection, phase, ite_true, Complex.ofReal_zero,
    zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
    mul_pow (-Complex.I), neg_sq, Complex.I_sq, neg_one_mul, sub_neg_eq_add,
    ha, one_mul, Complex.ofReal_pow]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
