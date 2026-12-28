module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Cap
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Superpose radial caps at all centers. A narrow radial average recovers any
compactly supported scalar angle, so the sphere fluxes determine the full
divergence of a locally integrable current, including its point charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation MeasureTheory Filter
open Stress.Geometry
open scoped Topology ContDiff

variable {m : ℕ} {J : Fin 3 → Point 2 → ℝ} {x : Config 2 m} {δ : Fin m → ℝ}

/-- One coordinate derivative of a scalar angle. -/
def slope (ξ : Point 2 → ℝ) (i : Fin 3) (p : Point 2) : ℝ := fderiv ℝ ξ p (Pi.single i 1)

theorem slope_continuous {ξ : Point 2 → ℝ} (hξ : ContDiff ℝ 1 ξ) (i : Fin 3) :
    Continuous (slope ξ i) :=
  (hξ.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem slope_compact {ξ : Point 2 → ℝ} (hc : HasCompactSupport ξ) (i : Fin 3) :
    HasCompactSupport (slope ξ i) := hc.fderiv_apply ℝ _

/-- A continuous joint weight with compact support is integrable against a
locally integrable function of the first variable. -/
theorem joint_integrable {f : Point 2 → ℝ} (hf : LocallyIntegrable f)
    {g : Point 2 × Point 2 → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun z : Point 2 × Point 2 => g z * f z.1) (volume.prod volume) := by
  have hl : LocallyIntegrable (fun z : Point 2 × Point 2 => f z.1) (volume.prod volume) := by
    apply locallyIntegrable_iff.mpr
    intro L hL
    have h₁ := hL.image continuous_fst
    have h₂ := hL.image continuous_snd
    have : IsFiniteMeasure ((volume : Measure (Point 2)).restrict (Prod.snd '' L)) :=
      isFiniteMeasure_restrict.mpr h₂.measure_lt_top.ne
    have hi := (hf.integrableOn_isCompact h₁).comp_fst (volume.restrict (Prod.snd '' L))
    refine IntegrableOn.mono_set (t := (Prod.fst '' L) ×ˢ (Prod.snd '' L)) ?_
      fun z hz => ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact hi
  exact hl.integrable_smul_left_of_hasCompactSupport hg hc

private theorem compact_joint {a b : Point 2 → ℝ} (ha : HasCompactSupport a)
    (hb : HasCompactSupport b) :
    HasCompactSupport fun z : Point 2 × Point 2 => a z.2 * b (z.1 - z.2) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((IsCompact.prod hb ha).image (f := fun w : Point 2 × Point 2 => (w.1 + w.2, w.2))
      (by fun_prop)) fun z hz => ?_
  have h := mul_ne_zero_iff.mp hz
  exact ⟨(z.1 - z.2, z.2), ⟨subset_tsupport _ h.2, subset_tsupport _ h.1⟩, by simp⟩

/-- The radial weight and its coordinate derivatives. -/
def cap (θ : ℝ → ℝ) (y : Point 2) : ℝ := θ (radius y ^ 2)

theorem cap_smooth {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) : ContDiff ℝ 1 (cap θ) := by
  have he : cap θ = fun y : Point 2 => θ (∑ i, y i ^ 2) := by
    funext y
    rw [cap, radius, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [he]
  exact hθ.comp (by fun_prop)

theorem slope_cap {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) (i : Fin 3) :
    slope (cap θ) i = capSlope θ i := by
  funext y
  have hr (z : Point 2) : radius z ^ 2 = ∑ j, z j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have he : cap θ = fun z : Point 2 => θ (∑ j, z j ^ 2) := funext fun z => by rw [cap, hr]
  have hs : HasFDerivAt (fun z : Point 2 => ∑ j, z j ^ 2)
      (∑ j, (2 * y j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) y := by
    refine HasFDerivAt.fun_sum fun j _ => ?_
    have h := (hasFDerivAt_apply (𝕜 := ℝ) j y).pow 2
    simpa using h
  have hd := ((hθ.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt y hs).fderiv
  rw [slope, capSlope, he, hr]
  change fderiv ℝ (θ ∘ fun z : Point 2 => ∑ j, z j ^ 2) y (Pi.single i 1) = _
  rw [hd]
  simp [Pi.single_apply]

theorem cap_compact {θ : ℝ → ℝ} {T : ℝ} (hT : ∀ t, T ≤ t → θ t = 0) :
    HasCompactSupport (cap θ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point 2) (|T| + 1)) fun y hy => ?_
  by_contra h
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at h
  exact hy (hT _ (far_of_norm h).le)

private theorem parts {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) {T : ℝ}
    (hT : ∀ t, T ≤ t → θ t = 0) {ξ : Point 2 → ℝ} (hξ : ContDiff ℝ 1 ξ) (i : Fin 3)
    (p : Point 2) :
    (∫ u, cap θ u * slope ξ i (p - u)) = ∫ c, ξ c * capSlope θ i (p - c) := by
  let g : Point 2 → ℝ := fun u => ξ (p - u)
  have hg : ContDiff ℝ 1 g := hξ.comp (contDiff_const.sub contDiff_id)
  have hg' (u : Point 2) : fderiv ℝ g u (Pi.single i 1) = -slope ξ i (p - u) := by
    have h := (hξ.differentiable one_ne_zero (p - u)).hasFDerivAt.comp u
      ((hasFDerivAt_const p u).sub (hasFDerivAt_id u))
    rw [show g = ξ ∘ (HSub.hSub p) from rfl, h.fderiv]
    simp [slope]
  have hc := cap_smooth hθ
  have hs := cap_compact (θ := θ) hT
  have h₁ : Integrable fun u => fderiv ℝ (cap θ) u (Pi.single i 1) * g u :=
    ((slope_continuous hc i).mul hg.continuous).integrable_of_hasCompactSupport
      (slope_compact hs i).mul_right
  have h₂ : Integrable fun u => cap θ u * fderiv ℝ g u (Pi.single i 1) :=
    (hc.continuous.mul (slope_continuous hg i)).integrable_of_hasCompactSupport hs.mul_right
  have h₃ : Integrable fun u => cap θ u * g u :=
    (hc.continuous.mul hg.continuous).integrable_of_hasCompactSupport hs.mul_right
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₃
    (fun u _ => hc.differentiable one_ne_zero u) (fun u _ => hg.differentiable one_ne_zero u)
  simp only [hg', mul_neg, integral_neg, neg_inj] at h
  rw [h, ← integral_sub_left_eq_self _ volume p]
  refine integral_congr_ae (.of_forall fun c => ?_)
  change slope (cap θ) i (p - c) * ξ (p - (p - c)) = _
  rw [slope_cap hθ, sub_sub_cancel, mul_comm]

/-- The defect after translating the angle. -/
def defect (J : Fin 3 → Point 2 → ℝ) (x : Config 2 m) (δ : Fin m → ℝ) (ξ : Point 2 → ℝ)
    (u : Point 2) : ℝ :=
  (∑ i, ∫ p, slope ξ i (p - u) * J i p) - ∑ k, δ k * ξ (x k - u)

theorem defect_average (hJ : HasSphereFlux J x δ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ)
    {T : ℝ} (hT : ∀ t, T ≤ t → θ t = 0) {ξ : Point 2 → ℝ} (hξ : ContDiff ℝ 1 ξ)
    (hc : HasCompactSupport ξ) :
    (∫ u, cap θ u * defect J x δ ξ u) = 0 := by
  have hcs := cap_compact (θ := θ) hT
  have hcc := (cap_smooth hθ).continuous
  have hA (i : Fin 3) := joint_integrable (hJ.integrable i)
    (g := fun z => cap θ z.2 * slope ξ i (z.1 - z.2))
    ((hcc.comp continuous_snd).mul
      ((slope_continuous hξ i).comp (continuous_fst.sub continuous_snd)))
    (compact_joint hcs (slope_compact hc i))
  have hB (i : Fin 3) := joint_integrable (hJ.integrable i)
    (g := fun z => ξ z.2 * capSlope θ i (z.1 - z.2))
    ((hξ.continuous.comp continuous_snd).mul
      ((capSlope_continuous hθ i).comp (continuous_fst.sub continuous_snd)))
    (compact_joint hc (capSlope_compact hT i))
  have hsum (k : Fin m) : Integrable fun u => cap θ u * (δ k * ξ (x k - u)) :=
    (hcc.mul (continuous_const.mul (hξ.continuous.comp
      (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport hcs.mul_right
  have hmain (i : Fin 3) : (∫ u, cap θ u * ∫ p, slope ξ i (p - u) * J i p) =
      ∫ c, ξ c * ∫ p, capSlope θ i (p - c) * J i p := by
    simp only [← integral_const_mul, ← mul_assoc]
    rw [integral_integral_swap (f := fun u p => cap θ u * slope ξ i (p - u) * J i p)
      (hA i).swap, integral_integral_swap
      (f := fun c p => ξ c * capSlope θ i (p - c) * J i p) (hB i).swap]
    simp only [integral_mul_const, parts hθ hT hξ i]
  have hi₁ (i : Fin 3) : Integrable fun u => cap θ u * ∫ p, slope ξ i (p - u) * J i p := by
    have h := (hA i).swap.integral_prod_left
    refine h.congr (.of_forall fun u => ?_)
    simp only [Function.comp_apply, Prod.swap_prod_mk, mul_assoc, integral_const_mul]
  have hi₂ (i : Fin 3) : Integrable fun c => ξ c * ∫ p, capSlope θ i (p - c) * J i p := by
    have h := (hB i).swap.integral_prod_left
    refine h.congr (.of_forall fun u => ?_)
    simp only [Function.comp_apply, Prod.swap_prod_mk, mul_assoc, integral_const_mul]
  have hcap (c : Point 2) : (∑ i, ∫ p, capSlope θ i (p - c) * J i p) =
      ∑ k, δ k * cap θ (x k - c) := by
    rw [← integral_finsetSum _ fun i _ => cap_integrable hJ hθ hT c i]
    exact cap_flux hJ hθ hT c
  have hflip (k : Fin m) : (∫ c, ξ c * (δ k * cap θ (x k - c))) =
      ∫ u, cap θ u * (δ k * ξ (x k - u)) := by
    rw [← integral_sub_left_eq_self _ volume (x k)]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [sub_sub_cancel]
    ring
  simp only [defect, mul_sub, Finset.mul_sum]
  rw [integral_sub (integrable_finsetSum _ fun i _ => hi₁ i)
    (integrable_finsetSum _ fun k _ => hsum k), integral_finsetSum _ fun i _ => hi₁ i,
    integral_finsetSum _ fun k _ => hsum k, sub_eq_zero]
  simp only [hmain]
  rw [← integral_finsetSum _ fun i _ => hi₂ i]
  simp only [← Finset.mul_sum, hcap]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ => hflip k
  · intro k _
    exact (hξ.continuous.mul (continuous_const.mul (hcc.comp
      (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport hc.mul_right

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
