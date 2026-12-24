module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Moment
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Local

/-! Even moments of two spin components. For a reading of the other components,
the joint moments depend only on the sum of the two exponents at each site -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large.Plane
open QuantumFieldTheory.SpinField.Critical.Charge

variable {I : Type} [Fintype I] {N : ℕ+} {a b : Fin N}

/-- The even powers of one spin component divided by the moments. -/
def axisRead (a : Fin N) (k : I → ℕ) (σ : I → Spin N) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal ((σ i).val a ^ 2) ^ k i * (half (k i))⁻¹

/-- The powers of the radius in one plane divided by the matchings. -/
def discRead (a b : Fin N) (k : I → ℕ) (σ : I → Spin N) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (radius a b (σ i) ^ 2) ^ k i * ((k i).factorial : ℝ≥0∞)⁻¹

theorem measurable_axisRead (k : I → ℕ) : Measurable (axisRead (N := N) a k) :=
  Finset.measurable_prod _ fun i _ => ((ENNReal.continuous_ofReal.comp
    ((((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp continuous_subtypeVal).comp
      (continuous_apply i)).pow 2)).measurable.pow_const _).mul measurable_const

theorem measurable_discRead (k : I → ℕ) : Measurable (discRead (N := N) a b k) :=
  Finset.measurable_prod _ fun i _ => ((ENNReal.continuous_ofReal.comp
    (((continuous_radius a b).comp (continuous_apply i)).pow 2)).measurable.pow_const _).mul
      measurable_const

/-- The integral of the angles at all sites. -/
theorem lintegral_angles (k l : I → ℕ) :
    ∫⁻ x, ∏ i, ENNReal.ofReal (XY.re (x i) ^ 2) ^ k i * ENNReal.ofReal (XY.im (x i) ^ 2) ^ l i
      ∂XY.product I = ∏ i, ENNReal.ofReal (angleMoment (k i) (l i)) := by
  have hp (z : Circle) (i : I) : 0 ≤ (XY.re z ^ 2) ^ k i * (XY.im z ^ 2) ^ l i := by positivity
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : I => XY.uniform)
    fun (i : I) z => (XY.re z ^ 2) ^ k i * (XY.im z ^ 2) ^ l i
  have hc : Continuous fun x : I → Circle => ∏ i, (XY.re (x i) ^ 2) ^ k i * (XY.im (x i) ^ 2) ^ l i :=
    continuous_finsetProd _ fun i _ => (continuous_angle_square _ _).comp (continuous_apply i)
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => angleMoment_nonneg _ _]
  refine Eq.trans ?_ (congrArg ENNReal.ofReal h)
  rw [ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (.of_forall fun x => Finset.prod_nonneg fun i _ => hp _ _)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => hp _ _]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_mul (pow_nonneg (sq_nonneg _) _), ENNReal.ofReal_pow (sq_nonneg _),
    ENNReal.ofReal_pow (sq_nonneg _)]

/-- Integration over the angles in one plane and over the other components. -/
theorem lintegral_joined (hab : a ≠ b) {G : (I → Spin N) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ σ, G σ ∂prior I N =
      ∫⁻ ω, ∫⁻ x, G (place hab (joined I hab (ω,1)) x) ∂XY.product I ∂discProduct a b I := by
  have hm := joined_preserving (N := N) I hab
  simp only [place_joined]
  exact (hm.lintegral_comp hG).symm.trans (lintegral_prod _ (hG.comp hm.measurable).aemeasurable)

/-- The joint moments of two components at a fixed reading of the others. -/
theorem lintegral_pair (hab : a ≠ b) {F : (I → Spin N) → ℝ≥0∞} (hF : Measurable F)
    (hv : ∀ σ x, F (place hab σ x) = F σ) (k l : I → ℕ) :
    ∫⁻ σ, F σ * (axisRead a k σ * axisRead b l σ) ∂prior I N =
      ∫⁻ σ, F σ * discRead a b (k + l) σ ∂prior I N := by
  have m1 : Measurable fun σ => F σ * (axisRead a k σ * axisRead b l σ) :=
    hF.mul ((measurable_axisRead k).mul (measurable_axisRead l))
  have m2 : Measurable fun σ => F σ * discRead a b (k + l) σ := hF.mul (measurable_discRead _)
  rw [lintegral_joined hab m1, lintegral_joined hab m2]
  refine lintegral_congr fun ω => ?_
  let σ := joined I hab (ω,1)
  have h1 (x : I → Circle) : axisRead a k (place hab σ x) * axisRead b l (place hab σ x) =
      (∏ i, ENNReal.ofReal (radius a b (σ i) ^ 2) ^ (k i + l i) * ((half (k i))⁻¹ * (half (l i))⁻¹)) *
        ∏ i, ENNReal.ofReal (XY.re (x i) ^ 2) ^ k i * ENNReal.ofReal (XY.im (x i) ^ 2) ^ l i := by
    simp only [axisRead, ← Finset.prod_mul_distrib, place_first, place_second]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _)]
    ring
  have h2 (x : I → Circle) : discRead a b (k + l) (place hab σ x) = discRead a b (k + l) σ := by
    simp only [discRead, radius_place]
  have hc : Measurable fun x : I → Circle => ∏ i, ENNReal.ofReal (XY.re (x i) ^ 2) ^ k i *
      ENNReal.ofReal (XY.im (x i) ^ 2) ^ l i := by
    have hr (i : I) : Measurable fun x : I → Circle => XY.re (x i) :=
      (XY.continuous_re.comp (continuous_apply i)).measurable
    have hi (i : I) : Measurable fun x : I → Circle => XY.im (x i) :=
      (XY.continuous_im.comp (continuous_apply i)).measurable
    exact Finset.measurable_prod _ fun i _ =>
      ((((hr i).pow_const 2).ennreal_ofReal).pow_const _).mul
        ((((hi i).pow_const 2).ennreal_ofReal).pow_const _)
  change ∫⁻ x, F (place hab σ x) * (axisRead a k (place hab σ x) * axisRead b l (place hab σ x))
    ∂XY.product I = ∫⁻ x, F (place hab σ x) * discRead a b (k + l) (place hab σ x) ∂XY.product I
  simp only [hv, h1, h2]
  rw [lintegral_const_mul _ (hc.const_mul _), lintegral_const_mul _ hc, lintegral_angles,
    lintegral_const, measure_univ, mul_one, ← Finset.prod_mul_distrib, discRead]
  refine congrArg (F σ * ·) (Finset.prod_congr rfl fun i _ => ?_)
  have hf : ((k i + l i).factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have he : ENNReal.ofReal (angleMoment (k i) (l i)) =
      half (k i) * half (l i) * ((k i + l i).factorial : ℝ≥0∞)⁻¹ := by
    rw [← angleMoment_eq, mul_assoc, ENNReal.mul_inv_cancel hf (ENNReal.natCast_ne_top _), mul_one]
  rw [he, Pi.add_apply]
  calc
    _ = ENNReal.ofReal (radius a b (σ i) ^ 2) ^ (k i + l i) * ((k i + l i).factorial : ℝ≥0∞)⁻¹ *
        (((half (k i))⁻¹ * half (k i)) * ((half (l i))⁻¹ * half (l i))) := by ring
    _ = _ := by
      rw [ENNReal.inv_mul_cancel (half_pos _) (half_ne_top _),
        ENNReal.inv_mul_cancel (half_pos _) (half_ne_top _), mul_one, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
