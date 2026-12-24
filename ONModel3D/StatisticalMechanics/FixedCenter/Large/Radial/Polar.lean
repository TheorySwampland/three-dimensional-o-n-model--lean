module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Moment
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-! Polar coordinates for a Gaussian vector with a linear source,
uniform-phase-diagram/arm/radial.md, lines 16–24. The direction has the uniform
law and the length has the law of the box as its largest value grows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

variable {N : ℕ+}

/-- The area of the unit sphere. -/
def area (N : ℕ+) : ℝ := ((volume : Measure (SpinSpace N)).toSphere univ).toReal

instance : Nontrivial (SpinSpace N) := by
  have : Nonempty (Fin (N : ℕ)) := ⟨⟨0, N.pos⟩⟩
  infer_instance

theorem toSphere_ne_zero : (volume : Measure (SpinSpace N)).toSphere univ ≠ 0 :=
  fun h => Measure.toSphere_ne_zero (volume : Measure (SpinSpace N)) (Measure.measure_univ_eq_zero.mp h)

theorem area_pos : 0 < area N := ENNReal.toReal_pos toSphere_ne_zero (measure_ne_top _ _)

theorem integral_toSphere (F : Spin N → ℝ) :
    ∫ s, F s ∂(volume : Measure (SpinSpace N)).toSphere = area N * ∫ s, F s ∂sphereLaw N := by
  have h := area_pos (N := N)
  rw [area] at h
  rw [sphereLaw, integral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.toReal_inv, area,
    mul_inv_cancel₀ h.ne', one_mul]

/-- Integration over the space in polar coordinates. -/
theorem polar {F : SpinSpace N → ℝ} (hF : Integrable F) :
    IntegrableOn (fun r : ℝ => r ^ ((N : ℕ) - 1) * ∫ s : Spin N, F (r • s.val) ∂sphereLaw N)
        (Ioi 0) ∧
      ∫ x, F x = area N *
        ∫ r in Ioi (0 : ℝ), r ^ ((N : ℕ) - 1) * ∫ s : Spin N, F (r • s.val) ∂sphereLaw N := by
  let μ : Measure (SpinSpace N) := volume
  let e := homeomorphUnitSphereProd (SpinSpace N)
  have hd : Module.finrank ℝ (SpinSpace N) = N := by simp
  have hm : MeasurePreserving e (μ.comap (↑)) (μ.toSphere.prod (Measure.volumeIoiPow ((N : ℕ) - 1))) := by
    have := μ.measurePreserving_homeomorphUnitSphereProd
    rwa [hd] at this
  let G (p : Spin N × Ioi (0 : ℝ)) : ℝ := F (p.2.val • p.1.val)
  have hG (x : ({0}ᶜ : Set (SpinSpace N))) : G (e x) = F x := by
    have h1 := congrArg Subtype.val (e.symm_apply_apply x)
    rw [homeomorphUnitSphereProd_symm_apply_coe] at h1
    exact congrArg F h1
  have hc : MeasurableSet ({0}ᶜ : Set (SpinSpace N)) := (measurableSet_singleton _).compl
  have hi : Integrable (fun x : ({0}ᶜ : Set (SpinSpace N)) => F x) (μ.comap (↑)) :=
    (integrableOn_iff_comap_subtypeVal hc).mp hF.integrableOn
  have hGi : Integrable G (μ.toSphere.prod (Measure.volumeIoiPow ((N : ℕ) - 1))) := by
    rw [← hm.integrable_comp_emb e.measurableEmbedding]
    exact hi.congr (ae_of_all _ fun x => (hG x).symm)
  have h1 : ∫ x, F x = ∫ p, G p ∂μ.toSphere.prod (Measure.volumeIoiPow ((N : ℕ) - 1)) := by
    rw [← hm.integral_comp e.measurableEmbedding]
    simp only [hG]
    rw [integral_subtype_comap hc F, restrict_compl_singleton]
  let K (r : ℝ) : ℝ := ∫ s : Spin N, F (r • s.val) ∂sphereLaw N
  have h2 : ∫ p, G p ∂μ.toSphere.prod (Measure.volumeIoiPow ((N : ℕ) - 1)) =
      area N * ∫ r : Ioi (0 : ℝ), K r ∂Measure.volumeIoiPow ((N : ℕ) - 1) := by
    rw [integral_prod_symm _ hGi, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun r => integral_toSphere _)
  have hK : Integrable (fun r : Ioi (0 : ℝ) => K r) (Measure.volumeIoiPow ((N : ℕ) - 1)) := by
    have h3 := hGi.integral_prod_right.const_mul (area N)⁻¹
    refine h3.congr (ae_of_all _ fun r => ?_)
    dsimp only
    rw [integral_toSphere, ← mul_assoc, inv_mul_cancel₀ area_pos.ne', one_mul]
  have hw : Measurable fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ ((N : ℕ) - 1)) :=
    (measurable_subtypeVal.pow_const _).ennreal_ofReal
  have hr (r : Ioi (0 : ℝ)) : (ENNReal.ofReal (r.val ^ ((N : ℕ) - 1))).toReal =
      r.val ^ ((N : ℕ) - 1) := ENNReal.toReal_ofReal (pow_nonneg r.property.out.le _)
  constructor
  · rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
    rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul' hw
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hK
    refine hK.congr (ae_of_all _ fun r => ?_)
    dsimp only
    rw [hr, smul_eq_mul]
    rfl
  · rw [h1, h2, Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul hw
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← integral_subtype_comap measurableSet_Ioi]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    dsimp only
    rw [hr, smul_eq_mul]

theorem integrable_gaussian {b : ℝ} (hb : 0 < b) :
    Integrable fun x : SpinSpace N => Real.exp (-b * ‖x‖ ^ 2) := by
  by_contra h
  have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := SpinSpace N) hb
  rw [integral_undef h] at h1
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne h1

theorem integrable_gaussian_sq :
    Integrable fun x : SpinSpace N => ‖x‖ ^ 2 / 2 * Real.exp (-(‖x‖ ^ 2 / 2)) := by
  refine ((integrable_gaussian (N := N) (b := 1 / 4) (by norm_num)).const_mul 2).mono'
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := Real.add_one_le_exp (‖x‖ ^ 2 / 4)
  have h2 : Real.exp (-(‖x‖ ^ 2 / 2)) = Real.exp (-(1 / 4) * ‖x‖ ^ 2) * Real.exp (-(‖x‖ ^ 2 / 4)) := by
    rw [← Real.exp_add]
    ring_nf
  have h3 : ‖x‖ ^ 2 / 4 * Real.exp (-(‖x‖ ^ 2 / 4)) ≤ 1 := by
    have h4 : Real.exp (‖x‖ ^ 2 / 4) * Real.exp (-(‖x‖ ^ 2 / 4)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc _ ≤ Real.exp (‖x‖ ^ 2 / 4) * Real.exp (-(‖x‖ ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_right (by linarith only [h1]) (Real.exp_pos _).le
      _ = 1 := h4
  rw [h2]
  have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(1 / 4) * ‖x‖ ^ 2)).le
  nlinarith only [h5]

/-- The total Gaussian mass. -/
def mass₀ (N : ℕ+) : ℝ := ∫ x : SpinSpace N, Real.exp (-(‖x‖ ^ 2 / 2))

/-- The Gaussian mean of half the square, not normalized. -/
def mass₁ (N : ℕ+) : ℝ := ∫ x : SpinSpace N, ‖x‖ ^ 2 / 2 * Real.exp (-(‖x‖ ^ 2 / 2))

theorem integrable_base : Integrable fun x : SpinSpace N => Real.exp (-(‖x‖ ^ 2 / 2)) :=
  (integrable_gaussian (N := N) (b := 1 / 2) (by norm_num)).congr
    (ae_of_all _ fun x => by dsimp only; ring_nf)

theorem mass₀_pos : 0 < mass₀ N := integral_exp_pos integrable_base

theorem exp_source (v x : SpinSpace N) : Real.exp (-(‖x‖ ^ 2 / 2) + ⟪x, v⟫_ℝ) =
    Real.exp (‖v‖ ^ 2 / 2) * Real.exp (-(‖x - v‖ ^ 2 / 2)) := by
  rw [← Real.exp_add, norm_sub_sq_real]
  ring_nf

theorem integrable_source (v : SpinSpace N) :
    Integrable fun x : SpinSpace N => Real.exp (-(‖x‖ ^ 2 / 2) + ⟪x, v⟫_ℝ) := by
  simp only [exp_source]
  exact ((integrable_base (N := N)).comp_sub_right v).const_mul _

theorem integral_source (v : SpinSpace N) :
    ∫ x : SpinSpace N, Real.exp (-(‖x‖ ^ 2 / 2) + ⟪x, v⟫_ℝ) = Real.exp (‖v‖ ^ 2 / 2) * mass₀ N := by
  simp only [exp_source]
  rw [integral_const_mul]
  exact congrArg _ (integral_sub_right_eq_self (fun x : SpinSpace N => Real.exp (-(‖x‖ ^ 2 / 2))) v)

theorem integrable_cross (v : SpinSpace N) :
    Integrable fun x : SpinSpace N => ⟪x, v⟫_ℝ * Real.exp (-(‖x‖ ^ 2 / 2)) := by
  refine ((integrable_gaussian_sq (N := N)).add
    ((integrable_base (N := N)).const_mul (‖v‖ ^ 2 / 2))).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h := abs_real_inner_le_norm x v
  have h1 : ‖x‖ * ‖v‖ ≤ ‖x‖ ^ 2 / 2 + ‖v‖ ^ 2 / 2 := by nlinarith only [sq_nonneg (‖x‖ - ‖v‖)]
  change _ ≤ ‖x‖ ^ 2 / 2 * Real.exp (-(‖x‖ ^ 2 / 2)) + ‖v‖ ^ 2 / 2 * Real.exp (-(‖x‖ ^ 2 / 2))
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (h.trans h1) (Real.exp_pos _).le

theorem integral_cross (v : SpinSpace N) :
    ∫ x : SpinSpace N, ⟪x, v⟫_ℝ * Real.exp (-(‖x‖ ^ 2 / 2)) = 0 := by
  have h := integral_neg_eq_self (fun x : SpinSpace N => ⟪x, v⟫_ℝ * Real.exp (-(‖x‖ ^ 2 / 2))) volume
  simp only [inner_neg_left, norm_neg, neg_mul, integral_neg] at h
  linarith only [h]

theorem shift_square (v x : SpinSpace N) : ‖x + v‖ ^ 2 / 2 * Real.exp (-(‖x‖ ^ 2 / 2)) =
    ‖x‖ ^ 2 / 2 * Real.exp (-(‖x‖ ^ 2 / 2)) + ⟪x, v⟫_ℝ * Real.exp (-(‖x‖ ^ 2 / 2)) +
      ‖v‖ ^ 2 / 2 * Real.exp (-(‖x‖ ^ 2 / 2)) := by
  rw [norm_add_sq_real]
  ring

theorem integrable_shift (v : SpinSpace N) :
    Integrable fun x : SpinSpace N => ‖x + v‖ ^ 2 / 2 * Real.exp (-(‖x‖ ^ 2 / 2)) := by
  simp only [shift_square]
  exact (integrable_gaussian_sq.add (integrable_cross v)).add (integrable_base.const_mul _)

theorem square_source (v x : SpinSpace N) : ‖x‖ ^ 2 / 2 * Real.exp (-(‖x‖ ^ 2 / 2) + ⟪x, v⟫_ℝ) =
    Real.exp (‖v‖ ^ 2 / 2) * (‖x - v + v‖ ^ 2 / 2 * Real.exp (-(‖x - v‖ ^ 2 / 2))) := by
  rw [exp_source, sub_add_cancel]
  ring

theorem integrable_square_source (v : SpinSpace N) :
    Integrable fun x : SpinSpace N => ‖x‖ ^ 2 / 2 * Real.exp (-(‖x‖ ^ 2 / 2) + ⟪x, v⟫_ℝ) := by
  simp only [square_source]
  exact ((integrable_shift v).comp_sub_right v).const_mul _

theorem integral_square_source (v : SpinSpace N) :
    ∫ x : SpinSpace N, ‖x‖ ^ 2 / 2 * Real.exp (-(‖x‖ ^ 2 / 2) + ⟪x, v⟫_ℝ) =
      Real.exp (‖v‖ ^ 2 / 2) * (mass₁ N + ‖v‖ ^ 2 / 2 * mass₀ N) := by
  simp only [square_source]
  rw [integral_const_mul]
  congr 1
  rw [integral_sub_right_eq_self
    (fun x : SpinSpace N => ‖x + v‖ ^ 2 / 2 * Real.exp (-(‖x‖ ^ 2 / 2))) v]
  simp only [shift_square]
  have h1 := integral_add ((integrable_gaussian_sq (N := N)).add (integrable_cross v))
    ((integrable_base (N := N)).const_mul (‖v‖ ^ 2 / 2))
  have h2 := integral_add (integrable_gaussian_sq (N := N)) (integrable_cross v)
  refine h1.trans ?_
  rw [integral_const_mul]
  refine congrArg (· + _) (h2.trans ?_)
  rw [integral_cross, add_zero]
  rfl


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
