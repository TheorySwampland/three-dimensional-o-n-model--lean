module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Calculus
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialMirror

/-! Square norms of a test with small support. A test which vanishes outside a ball
of radius `r` obeys the Poincaré inequality, so its Dirichlet energy is bounded by
the maximum of its Laplacian and five powers of `r`. A centered coordinate factor
gains one more power in each norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (axisDerivative)
open QuantumFieldTheory.SpinField.Critical (RealTest)

/-- Multiplication by a coordinate. -/
def coord (a : Fin 3) : RealTest →L[ℝ] RealTest :=
  SchwartzMap.smulLeftCLM ℝ fun y : Point 2 => y a

theorem coord_apply (a : Fin 3) (f : RealTest) (y : Point 2) : coord a f y = y a * f y := by
  have h : (fun y : Point 2 => y a).HasTemperateGrowth :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).hasTemperateGrowth
  exact SchwartzMap.smulLeftCLM_apply_apply h f y

theorem axisDerivative_coord (i a : Fin 3) (f : RealTest) :
    axisDerivative i (coord a f) = (if i = a then f else 0) + coord a (axisDerivative i f) := by
  ext y
  have he : ⇑(coord a f) = (fun y => y a) * ⇑f := funext (coord_apply a f)
  have hd : HasFDerivAt (fun y : Point 2 => y a) (ContinuousLinearMap.proj a : Point 2 →L[ℝ] ℝ) y :=
    (ContinuousLinearMap.proj a : Point 2 →L[ℝ] ℝ).hasFDerivAt
  change fderiv ℝ (⇑(coord a f)) y (Pi.single i 1) = _
  rw [he, (hd.mul (f.hasFDerivAt y)).fderiv]
  change y a * axisDerivative i f y + f y * (Pi.single i 1 : Point 2) a =
    (if i = a then f else 0) y + coord a (axisDerivative i f) y
  rw [coord_apply]
  by_cases h : i = a
  · subst h
    simp
    ring
  · simp [h, Ne.symm h]

theorem tsupport_coord_subset (a : Fin 3) (f : RealTest) : tsupport (⇑(coord a f)) ⊆ tsupport (⇑f) := by
  refine closure_mono fun y hy hf => hy ?_
  rw [coord_apply, hf, mul_zero]

/-- Multiplication by the difference of a coordinate and a constant. -/
def centered (a : Fin 3) (z : ℝ) (f : RealTest) : RealTest := coord a f - z • f

theorem centered_apply (a : Fin 3) (z : ℝ) (f : RealTest) (y : Point 2) :
    centered a z f y = (y a - z) * f y := by
  simp only [centered, sub_apply, coord_apply, smul_apply, smul_eq_mul, sub_mul]

theorem axisDerivative_centered (i a : Fin 3) (z : ℝ) (f : RealTest) :
    axisDerivative i (centered a z f) = (if i = a then f else 0) + centered a z (axisDerivative i f) := by
  simp only [centered, map_sub, map_smul, axisDerivative_coord]
  abel

theorem integrable_sq (f : RealTest) : Integrable fun y => f y ^ 2 := by
  simpa only [sq] using integrable_mul f f

theorem gradientEnergy_eq (f : RealTest) :
    gradientEnergy f = ∑ i, ∫ y, axisDerivative i f y ^ 2 := rfl

variable {f : RealTest} {x : Point 2} {r : ℝ}

/-- The Poincaré inequality in one coordinate. -/
theorem integral_sq_le (hf : ∀ y, r < ‖y - x‖ → f y = 0) (i : Fin 3) :
    (∫ y, f y ^ 2) ≤ 4 * r^2 * ∫ y, axisDerivative i f y ^ 2 := by
  let g := axisDerivative i f
  have h1 : (∫ y, f y * axisDerivative i (centered i (x i) f) y) =
      -∫ y, g y * centered i (x i) f y :=
    SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := volume) f _ (Pi.single i 1 : Point 2)
  have h2 (y : Point 2) : f y * axisDerivative i (centered i (x i) f) y =
      f y ^ 2 + g y * centered i (x i) f y := by
    simp only [axisDerivative_centered, ite_true, add_apply, centered_apply, g]
    ring
  simp only [h2] at h1
  rw [integral_add (integrable_sq f) (integrable_mul g _)] at h1
  have h3 : -(2 * ∫ y, g y * centered i (x i) f y) ≤
      ∫ y, (1/2 * f y ^ 2 + 2 * r^2 * g y ^ 2) := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_mono ((integrable_mul g _).const_mul 2).neg
      (((integrable_sq f).const_mul _).add ((integrable_sq g).const_mul _)) fun y => ?_
    simp only [centered_apply]
    by_cases hy : r < ‖y - x‖
    · rw [hf y hy]
      nlinarith only [mul_nonneg (sq_nonneg r) (sq_nonneg (g y))]
    · have ha : |y i - x i| ≤ r := (norm_le_pi_norm (y - x) i).trans (not_lt.mp hy)
      have hb : (y i - x i)^2 ≤ r^2 := sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
      nlinarith only [sq_nonneg (f y + 2 * (y i - x i) * g y),
        mul_le_mul_of_nonneg_right hb (sq_nonneg (g y))]
  rw [integral_add ((integrable_sq f).const_mul _) ((integrable_sq g).const_mul _),
    integral_const_mul, integral_const_mul] at h3
  change _ ≤ 4 * r^2 * ∫ y, g y ^ 2
  linarith only [h1, h3]

theorem integral_sq_le_energy (hf : ∀ y, r < ‖y - x‖ → f y = 0) :
    (∫ y, f y ^ 2) ≤ 4 * r^2 * gradientEnergy f := by
  refine (integral_sq_le hf 0).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Finset.single_le_sum (f := fun i => ∫ y, axisDerivative i f y ^ 2)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ _)

/-- A bounded test on a ball. -/
theorem integral_sq_le_ball (hr : 0 < r) {L : ℝ} (hb : ∀ y, ‖f y‖ ≤ L)
    (hf : ∀ y, r < ‖y - x‖ → f y = 0) : (∫ y, f y ^ 2) ≤ 8 * r^3 * L^2 := by
  have hv : volume.real (Metric.closedBall x r) = 8 * r^3 := by
    rw [Measure.real, Real.volume_pi_closedBall x hr.le, ENNReal.toReal_ofReal (by positivity),
      Fintype.card_fin]
    ring
  have hi : Integrable ((Metric.closedBall x r).indicator fun _ => L^2) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine (integral_mono (integrable_sq f) hi fun y => ?_).trans_eq ?_
  · by_cases hy : y ∈ Metric.closedBall x r
    · rw [Set.indicator_of_mem hy]
      have h := pow_le_pow_left₀ (norm_nonneg _) (hb y) 2
      rwa [Real.norm_eq_abs, sq_abs] at h
    · rw [Set.indicator_of_notMem hy]
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
      simp [hf y hy]
  · rw [integral_indicator measurableSet_closedBall, setIntegral_const, hv, smul_eq_mul]

/-- The Dirichlet energy of a test on a ball with bounded Laplacian. -/
theorem gradientEnergy_le (hr : 0 < r) {M : ℝ} (hM : ∀ y, ‖negativeLaplace f y‖ ≤ M)
    (hf : ∀ y, r < ‖y - x‖ → f y = 0) : gradientEnergy f ≤ 32 * r^5 * M^2 := by
  let g := negativeLaplace f
  have hg (y) (hy : r < ‖y - x‖) : g y = 0 := by
    by_contra h
    have hs : tsupport (⇑f) ⊆ Metric.closedBall x r := by
      refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra hn
      exact hz (hf z (not_le.mp hn))
    have h1 := Metric.mem_closedBall.mp
      (hs (tsupport_negativeLaplace_subset f (subset_tsupport (⇑g) h)))
    rw [dist_eq_norm] at h1
    exact h1.not_gt hy
  have h1 := integral_sq_le_energy hf
  have h2 := integral_sq_le_ball hr hM hg
  have h3 : gradientEnergy f ≤ ∫ y, ((8 * r^2)⁻¹ * f y ^ 2 + 2 * r^2 * g y ^ 2) := by
    rw [← integral_mul_negativeLaplace]
    refine integral_mono (integrable_mul f g)
      (((integrable_sq f).const_mul _).add ((integrable_sq g).const_mul _)) fun y => ?_
    have h : (8 * r^2)⁻¹ * f y ^ 2 + 2 * r^2 * g y ^ 2 - f y * g y =
        (8 * r^2)⁻¹ * (f y - 4 * r^2 * g y)^2 := by
      field_simp
      ring
    have h' : 0 ≤ (8 * r^2)⁻¹ * (f y - 4 * r^2 * g y)^2 := by positivity
    exact sub_nonneg.mp (h ▸ h')
  rw [integral_add ((integrable_sq f).const_mul _) ((integrable_sq g).const_mul _),
    integral_const_mul, integral_const_mul] at h3
  have h4 : (8 * r^2)⁻¹ * ∫ y, f y ^ 2 ≤ gradientEnergy f / 2 := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    field_simp
    ring
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * r^2)
  linarith only [h3, h4, h5]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
