module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrable traces and the linear-in-height estimate on the cylindrical side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder

open Filter Set MeasureTheory
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q d M : ℝ} {F G : ℝ → ℂ → Fin 3 → E}

def slope (q : ℝ) (z : ℂ) : ℝ :=
  ‖fderiv ℝ (plateAt q) z Complex.I‖ + ‖fderiv ℝ (plateAt q) z 1‖

def sidePrice (q : ℝ) : ℝ := (9/8:ℝ) * ∫ z, slope q z

theorem slope_nonneg (q : ℝ) (z : ℂ) : 0 ≤ slope q z := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem sidePrice_nonneg (q : ℝ) : 0 ≤ sidePrice q :=
  mul_nonneg (by norm_num) (integral_nonneg (slope_nonneg q))

theorem slope_integrable (hq : 0 < q) : Integrable (slope q) := by
  have h := (plateAt_smooth q).continuous_fderiv (by simp)
  refine Continuous.integrable_of_hasCompactSupport
    (((h.clm_apply continuous_const).norm).add (h.clm_apply continuous_const).norm) ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0:ℂ) (5*q)) fun z hz => ?_
  rw [mem_closedBall_zero_iff,not_le] at hz
  change slope q z = 0
  simp [slope,(plate_outer hq hz).fderiv_eq]

theorem EdgeBound.time (h : EdgeBound q d F M) (hq : 0 < q) (hd : 0 < d)
    {τ : ℝ} (hτ : τ ∈ Ioc 0 (9*d/8)) :
    ‖height d τ • ∫ z, edge q F τ z‖ ≤ (∫ z, slope q z) * M := by
  rw [norm_smul,Real.norm_of_nonneg (height_bounds hd τ).1,← integral_mul_const]
  refine (mul_le_of_le_one_left (norm_nonneg _) (height_bounds hd τ).2).trans ?_
  refine norm_integral_le_of_norm_le ((slope_integrable hq).mul_const M) (.of_forall fun z => ?_)
  by_cases hz : 4*q ≤ ‖z‖ ∧ ‖z‖ ≤ 5*q
  · have ha := h τ hτ.1 hτ.2 z hz.1 hz.2 0 (by decide)
    have hb := h τ hτ.1 hτ.2 z hz.1 hz.2 1 (by decide)
    rw [edge,slope,add_mul]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  · have hz' : 5*q < ‖z‖ ∨ ‖z‖ < 4*q :=
      or_iff_not_imp_left.mpr fun ha => lt_of_not_ge fun hb => hz ⟨hb,not_lt.mp ha⟩
    have hM : 0 ≤ M := by
      have hnorm : ‖((4*q:ℝ) : ℂ)‖ = 4*q := by rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      exact (norm_nonneg _).trans (h τ hτ.1 hτ.2 _ hnorm.ge (by rw [hnorm]; linarith) 0 (by decide))
    rw [edge_zero hq hz',norm_zero]
    exact mul_nonneg (slope_nonneg q z) hM

theorem side_bound (hq : 0 < q) (hd : 0 < d) (h : EdgeBound q d F M) :
    ‖side q d F‖ ≤ sidePrice q * M * d := by
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
    (fun _ hτ => h.time hq hd hτ)).trans_eq ?_
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left (by positivity : 0 ≤ 9*d/8),sidePrice]
  ring

theorem Regular.side_integrable (h : Regular q d F) (hq : 0 < q) (hd : 0 < d)
    (hb : EdgeBound q d F M) :
    IntegrableOn (fun τ => height d τ • ∫ z, edge q F τ z) (Ioc 0 (9*d/8)) := by
  have hc := (height_smooth hd).continuous.continuousOn.smul (h.side_plane hq)
  exact IntegrableOn.of_bound measure_Ioc_lt_top (hc.aestronglyMeasurable measurableSet_Ioc) _
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hτ => hb.time hq hd hτ)

theorem Regular.cap_integrable (h : Regular q d F) (hq : 0 < q) (hd : 0 < d) :
    IntegrableOn (fun τ => pulse d τ • ∫ z, plateAt q z • F τ z 2) (Ioc 0 (9*d/8)) := by
  let f (τ : ℝ) := pulse d τ • ∫ z, plateAt q z • F τ z 2
  have hc : ContinuousOn f (Ioc 0 (9*d/8)) :=
    (pulse_smooth d).continuous.continuousOn.smul (h.cap_plane hq)
  have hs : Icc d (9*d/8) ⊆ Ioc 0 (9*d/8) := fun _ ht => ⟨hd.trans_le ht.1,ht.2⟩
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.mono hs)
  refine IntegrableOn.of_bound measure_Ioc_lt_top (hc.aestronglyMeasurable measurableSet_Ioc)
    (max B 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  rcases le_total d τ with ht | ht
  · exact (hB τ ⟨ht,hτ.2⟩).trans (le_max_left _ _)
  · simp only [pulse_lo hd ht,zero_smul,norm_zero]
    exact le_max_right _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder
end
