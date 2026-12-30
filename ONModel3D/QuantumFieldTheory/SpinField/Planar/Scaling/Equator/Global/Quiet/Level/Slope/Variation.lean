module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Layer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Layer
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The averaged variation of a layer. A constant added to the profile is
moved to the weight by a translation of the radius, which gives the radial
derivative. The remaining properties of a first order response follow from
the order, except for the supermodularity, which is kept as a hypothesis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Layer

open Filter MeasureTheory Set
open scoped Topology NNReal

variable {ρ : ℝ → C(Circle, ℝ) → ℝ} {α β δ : ℝ} {η : ℝ → ℝ}
    (L : Layer ρ α β δ)

include L

omit L in
private theorem scale_add (f : C(Circle, ℝ)) (c h : ℝ) :
    h • (f + ContinuousMap.const Circle c) = h • f + ContinuousMap.const Circle (h*c) := by
  ext z
  change h * (f z + c) = h * f z + h * c
  ring

omit L in
private theorem room (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ioo α β) :
    ∃ κ > 0, ∃ a b, Icc a b ⊆ Ioo α β ∧ ∀ s, |s| ≤ κ → ∀ r, η (r - s) ≠ 0 → r ∈ Icc a b ∧ r - s ∈ Ioo α β := by
  obtain ⟨κ,hκ,hsub⟩ := hc.isCompact.exists_cthickening_subset_open isOpen_Ioo hs
  have hcomp : IsCompact (Metric.cthickening κ (tsupport η)) := hc.isCompact.cthickening
  have hm (s : ℝ) (hs' : |s| ≤ κ) (r : ℝ) (hr : η (r-s) ≠ 0) :
      r ∈ Metric.cthickening κ (tsupport η) := by
    refine Metric.mem_cthickening_of_dist_le r (r-s) κ _ (subset_tsupport _ hr) ?_
    rwa [Real.dist_eq, sub_sub_cancel]
  rcases (Metric.cthickening κ (tsupport η)).eq_empty_or_nonempty with he | hne
  · refine ⟨κ,hκ,1,0,by rw [Icc_eq_empty (by norm_num)]; exact empty_subset _,fun s hs' r hr => ?_⟩
    have hx := hm s hs' r hr
    rw [he] at hx
    exact absurd hx (notMem_empty r)
  · obtain ⟨a,ha,hal⟩ := hcomp.exists_isLeast hne
    obtain ⟨b,hb,hbu⟩ := hcomp.exists_isGreatest hne
    exact ⟨κ,hκ,a,b,fun x hx => ⟨(hsub ha).1.trans_le hx.1,hx.2.trans_lt (hsub hb).2⟩,
      fun s hs' r hr => ⟨⟨hal (hm s hs' r hr),hbu (hm s hs' r hr)⟩,hs (subset_tsupport _ hr)⟩⟩

/-- Adding a constant to the profile. -/
theorem variation_shift (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ Ioo α β) (f : C(Circle, ℝ)) (c : ℝ) :
    Tendsto (fun h => variation ρ η h (f + ContinuousMap.const _ c) - variation ρ η h f) (𝓝[>] 0)
      (𝓝 (c * -∫ r, deriv η r * ρ r 0)) := by
  obtain ⟨κ,hκ,a,b,hab,hroom⟩ := room hc hs
  obtain ⟨K,hK⟩ := hη.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨C,hC₀,hC⟩ := L.lip
  have hz : ‖(0 : C(Circle, ℝ))‖ < δ := by rw [norm_zero]; exact L.pos
  obtain ⟨B,hB⟩ : ∃ B : ℝ, ∀ r ∈ Icc a b, |ρ r 0| ≤ B := by
    obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image ((L.continuousOn hz).mono hab).abs
    exact ⟨B,fun r hr => hB ⟨r,hr,rfl⟩⟩
  have hsc : ∀ᶠ h : ℝ in 𝓝[>] 0, |h*c| ≤ κ := by
    have ht : Tendsto (fun h : ℝ => |h*c|) (𝓝 0) (𝓝 |0*c|) :=
      (show Continuous fun h : ℝ => |h*c| by fun_prop).tendsto 0
    rw [zero_mul, abs_zero] at ht
    exact ((ht.mono_left nhdsWithin_le_nhds).eventually_lt_const hκ).mono fun _ h => h.le
  let F (h r : ℝ) := h⁻¹ * ((η (r - h*c) - η r) * ρ r (h • f))
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, ∫ r, F h r =
      variation ρ η h (f + ContinuousMap.const _ c) - variation ρ η h f := by
    filter_upwards [self_mem_nhdsWithin,hsc,small L.pos f,
      small L.pos (f + ContinuousMap.const _ c)] with h hh h₁ h₂ h₃
    rw [L.variation_sub hη.continuous hc hs h₃ h₂, integral_const_mul]
    congr 1
    have hη' : Continuous fun r => η (r - h*c) := hη.continuous.comp (by fun_prop)
    have hc' : HasCompactSupport fun r => η (r - h*c) :=
      hc.comp_homeomorph (Homeomorph.subRight (h*c))
    have hs' : tsupport (fun r => η (r - h*c)) ⊆ Ioo α β := by
      refine (closure_minimal (fun r hr => ?_) isClosed_Icc).trans hab
      exact (hroom _ h₁ r hr).1
    have i₁ := L.integrable hη' hc' hs' h₂
    have i₂ := L.integrable hη.continuous hc hs h₂
    have i₃ := L.integrable hη.continuous hc hs h₃
    simp only [sub_mul, mul_sub]
    rw [integral_sub i₁ i₂, integral_sub i₃ i₂]
    congr 1
    rw [← integral_add_right_eq_self (fun r => η (r - h*c) * ρ r (h • f)) (h*c)]
    refine integral_congr_ae (.of_forall fun r => ?_)
    dsimp only
    rw [add_sub_cancel_right]
    by_cases hr : η r = 0
    · rw [hr, zero_mul, zero_mul]
    · have hr₁ := hs (subset_tsupport _ hr)
      have hr₂ := hroom (h*c) h₁ (r+h*c) (by rwa [add_sub_cancel_right])
      rw [scale_add] at h₃ ⊢
      rw [L.shift r hr₁ (h*c) (hab hr₂.1) _ h₂ h₃]
  refine Tendsto.congr' he ?_
  have hlim : c * -∫ r, deriv η r * ρ r 0 = ∫ r, -(c * deriv η r) * ρ r 0 := by
    rw [mul_neg, ← integral_const_mul, ← integral_neg]
    exact integral_congr_ae (.of_forall fun r => by ring)
  rw [hlim]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Icc a b).indicator fun _ => (K * |c|) * (B + C*δ)) ?_ ?_ ?_ ?_
  · filter_upwards [hsc,small L.pos f] with h h₁ h₂
    have hη' : Continuous fun r => η (r - h*c) := hη.continuous.comp (by fun_prop)
    have hc' : HasCompactSupport fun r => η (r - h*c) :=
      hc.comp_homeomorph (Homeomorph.subRight (h*c))
    have hs' : tsupport (fun r => η (r - h*c)) ⊆ Ioo α β := by
      refine (closure_minimal (fun r hr => ?_) isClosed_Icc).trans hab
      exact (hroom _ h₁ r hr).1
    have hi := (L.integrable hη' hc' hs' h₂).sub (L.integrable hη.continuous hc hs h₂)
    refine (hi.const_mul h⁻¹).aestronglyMeasurable.congr (.of_forall fun r => ?_)
    dsimp only [F, Pi.sub_apply]
    ring
  · filter_upwards [self_mem_nhdsWithin,hsc,small L.pos f] with h hh h₁ h₂
    refine .of_forall fun r => ?_
    by_cases hr : r ∈ Icc a b
    · rw [indicator_of_mem hr, Real.norm_eq_abs]
      have hh' : (0:ℝ) < h := hh
      have h₃ : |η (r - h*c) - η r| ≤ K * (h*|c|) := by
        have hd := hK.dist_le_mul (r - h*c) r
        rwa [Real.dist_eq, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hh'] at hd
      have h₄ : |ρ r (h • f)| ≤ B + C*δ := by
        have h₅ := hC r (hab hr) _ _ h₂ hz
        rw [sub_zero] at h₅
        have h₆ := mul_le_mul_of_nonneg_left h₂.le hC₀
        have h₇ := hB r hr
        have h₈ := abs_sub_abs_le_abs_sub (ρ r (h • f)) (ρ r 0)
        linarith only [h₅,h₆,h₇,h₈]
      dsimp only [F]
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hh')]
      have h₉ := mul_le_mul h₃ h₄ (abs_nonneg _) (by positivity)
      calc
        _ ≤ h⁻¹ * (K * (h*|c|) * (B + C*δ)) := mul_le_mul_of_nonneg_left h₉ (inv_nonneg.mpr hh'.le)
        _ = _ := by field_simp
    · rw [indicator_of_notMem hr]
      have h₃ : η (r - h*c) = 0 := by
        by_contra hne
        exact hr (hroom _ h₁ r hne).1
      have h₄ : η r = 0 := by
        by_contra hne
        exact hr (hroom 0 (by rw [abs_zero]; exact hκ.le) r (by rwa [sub_zero])).1
      dsimp only [F]
      rw [h₃, h₄, sub_self, zero_mul, mul_zero, norm_zero]
  · exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  · refine .of_forall fun r => ?_
    have h₁ : Tendsto (fun h : ℝ => h⁻¹ * (η (r - h*c) - η r)) (𝓝[>] 0) (𝓝 (-(c * deriv η r))) := by
      have hd : HasDerivAt (fun h : ℝ => η (r - h*c)) (-(c * deriv η r)) 0 := by
        have hi : HasDerivAt (fun h : ℝ => r - h*c) (-c) 0 := by
          simpa using ((hasDerivAt_id (0:ℝ)).mul_const c).const_sub r
        have ho := ((hη.differentiable one_ne_zero) r).hasDerivAt
        have hc := HasDerivAt.scomp_of_eq (0:ℝ) ho hi (by simp)
        refine hc.congr_deriv ?_
        rw [smul_eq_mul, neg_mul]
      have ht := hd.tendsto_slope_zero_right
      simpa using ht
    by_cases hr : r ∈ Ioo α β
    · have h₂ : Tendsto (fun h : ℝ => ρ r (h • f)) (𝓝[>] 0) (𝓝 (ρ r 0)) := by
        refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
          (g := fun h : ℝ => C * ‖h • f‖) ?_ ?_)
        · filter_upwards [small L.pos f] with h hh
          have hl := hC r hr _ _ hh hz
          rwa [sub_zero] at hl
        · have ht : Tendsto (fun h : ℝ => C * ‖h • f‖) (𝓝 0) (𝓝 (C * ‖(0:ℝ) • f‖)) :=
            (show Continuous fun h : ℝ => C * ‖h • f‖ by fun_prop).tendsto 0
          rw [zero_smul, norm_zero, mul_zero] at ht
          exact ht.mono_left nhdsWithin_le_nhds
      refine (h₁.mul h₂).congr fun h => ?_
      dsimp only [F]
      ring
    · have hd : deriv η r = 0 := by
        by_contra hne
        exact hr (hs (tsupport_deriv_subset (subset_tsupport _ hne)))
      rw [hd, mul_zero, neg_zero, zero_mul]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsc] with h hh
      have h₃ : η (r - h*c) = 0 := by
        by_contra hne
        exact hr (hab (hroom _ hh r hne).1)
      have h₄ : η r = 0 := image_eq_zero_of_notMem_tsupport fun h => hr (hs h)
      dsimp only [F]
      rw [h₃, h₄, sub_self, zero_mul, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Layer
