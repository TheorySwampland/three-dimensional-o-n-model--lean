module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Upper
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The thin sector of the half space just above the half plane where the
second axis of space is positive. Its field has a scale proportional to the
angle, because the planar energy of the weight times the distance from the
edge is finite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical MeasureTheory Set Real
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Recovery.Plane (future)
open Rigid.Special.Axis.Reading (event)
open scoped ContDiff

variable {Δ d A r s : ℝ} {F : Point 2 → ℝ}

/-- The spherical weight on the plane times the distance from the origin. -/
def base (d : ℝ) (p : Plane) : ℝ := ‖p‖ * (1 + ‖p‖^2/4) ^ (-d)

theorem base_nonneg (d : ℝ) (p : Plane) : 0 ≤ base d p := by
  unfold base
  positivity

theorem base_measurable (d : ℝ) : Measurable (base d) := by
  unfold base
  fun_prop

theorem base_le_power (d : ℝ) (p : Plane) : base d p ≤ 2 * (1 + ‖p‖^2/4) ^ (1/2-d) := by
  have hq : 0 < 1 + ‖p‖^2/4 := by positivity
  have h₁ : ‖p‖ ≤ 2 * (1 + ‖p‖^2/4) ^ (1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h : ‖p‖/2 ≤ Real.sqrt (1 + ‖p‖^2/4) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow]
      norm_num
    linarith only [h]
  rw [base, sub_eq_add_neg, rpow_add hq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₁ (rpow_nonneg hq.le _)

theorem base_le (hd : 1/2 ≤ d) (p : Plane) : |base d p| ≤ 2 := by
  rw [abs_of_nonneg (base_nonneg d p)]
  refine (base_le_power d p).trans (mul_le_of_le_one_right zero_le_two ?_)
  exact rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by linarith only [hd])

theorem base_integrable (hd : 3/2 < d) : Integrable (base d) := by
  have hr : (Module.finrank ℝ Plane : ℝ) < 2*d-1 := by
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat]
    linarith only [hd]
  have he := integrable_rpow_neg_one_add_norm_sq (E := Plane) (μ := volume) hr
  refine (he.const_mul (2 * (1/4 : ℝ)^(1/2-d))).mono' (base_measurable d).aestronglyMeasurable
    (.of_forall fun p => ?_)
  rw [norm_of_nonneg (base_nonneg d p), show -(2*d-1)/2 = 1/2-d by ring, mul_assoc,
    ← mul_rpow (by norm_num) (by positivity)]
  refine (base_le_power d p).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  apply rpow_le_rpow_of_nonpos (by positivity) _ (by linarith only [hd])
  linarith only

/-- The planar energy of the weight times the distance from the edge. -/
def size (Δ : ℝ) : ℝ := (flat (2*Δ) (base (3-Δ))).toReal

theorem flat_base (hΔ : Δ ∈ Ioo (0:ℝ) 1) : flat (2*Δ) (base (3-Δ)) < ⊤ :=
  flat_lt_top (by linarith only [hΔ.1]) (by linarith only [hΔ.2]) (base_measurable _)
    (base_integrable (d := 3-Δ) (by linarith only [hΔ.2]))
    (base_le (d := 3-Δ) (by linarith only [hΔ.2]))

theorem size_nonneg (Δ : ℝ) : 0 ≤ size Δ := ENNReal.toReal_nonneg

/-- A density whose integral in time is at most r times the base has energy
at most r squared times the size. -/
theorem energy_le_size (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hF : Measurable F) (hr : 0 ≤ r)
    (h : ∀ p : Plane, ∫⁻ t : ℝ, ‖F (event.symm (t,p))‖ₑ ≤ ENNReal.ofReal (r * base (3-Δ) p)) :
    energy Δ F ≤ r^2 * size Δ := by
  have he := energy_le_flat (m := fun p => r * base (3-Δ) p) hΔ.1 hF fun p => (h p).trans_eq
    (Real.eNorm_of_nonneg (mul_nonneg hr (base_nonneg _ _))).symm
  rw [flat_smul, Real.eNorm_of_nonneg hr,
    ← ENNReal.ofReal_toReal (a := flat (2*Δ) (base (3-Δ))) (flat_base hΔ).ne,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (size_nonneg Δ))).mp he

theorem weight_event_le (hd : 0 ≤ d) (t : ℝ) (p : Plane) :
    Sphere.weight d (event.symm (t,p)) ≤ (1 + ‖p‖^2/4) ^ (-d) := by
  have hr : ‖p‖ ≤ radius (event.symm (t,p)) := by
    have h := Rigid.Special.Axis.Transfer.norm_sub_le_event_radius t 0 p 0
    rwa [sub_zero, show event.symm ((0:ℝ),(0:Plane)) = 0 from event.symm.map_zero, sub_zero] at h
  refine rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.mpr hd)
  gcongr

/-- The factor that vanishes in the sector and is one above twice the sector. -/
def mask (s : ℝ) (x : Point 2) : ℝ := 1 - smoothTransition (s * (x 2 / x 0) - 1)

theorem mask_smooth (s : ℝ) : ContDiffOn ℝ ∞ (mask s) future := by
  refine contDiffOn_const.sub (smoothTransition.contDiff.comp_contDiffOn
    ((contDiffOn_const.mul (ContDiffOn.div ?_ ?_ fun x hx => ?_)).sub contDiffOn_const))
  · exact ContDiff.contDiffOn (by fun_prop)
  · exact ContDiff.contDiffOn (by fun_prop)
  · exact (show 0 < x 0 from hx).ne'

theorem mask_nonneg (s : ℝ) (x : Point 2) : 0 ≤ mask s x := sub_nonneg.mpr (smoothTransition.le_one _)

theorem mask_le (s : ℝ) (x : Point 2) : mask s x ≤ 1 := sub_le_self _ (smoothTransition.nonneg _)

theorem mask_one {x : Point 2} (hx : x ∈ future) (h : s * x 2 ≤ x 0) : mask s x = 1 := by
  have h₀ : 0 < x 0 := hx
  rw [mask, smoothTransition.zero_of_nonpos, sub_zero]
  rw [← mul_div_assoc, sub_nonpos]
  exact (div_le_one h₀).mpr h

theorem mask_zero {x : Point 2} (hx : x ∈ future) (h : 2 * x 0 ≤ s * x 2) : mask s x = 0 := by
  have h₀ : 0 < x 0 := hx
  rw [mask, smoothTransition.one_of_one_le, sub_self]
  rw [← mul_div_assoc, le_sub_iff_add_le, le_div_iff₀ h₀]
  linarith only [h]

/-- The energy of the part of a density in the thin sector. -/
theorem sector_energy (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hA : 0 ≤ A) (h : Upper (3-Δ) A F) (hm : Measurable F)
    (hs : 0 ≤ s) :
    energy Δ (future.indicator fun x => F x * (1 - mask s x)) ≤ (A * s)^2 * size Δ := by
  have hfm : MeasurableSet (future : Set (Point 2)) := measurableSet_lt measurable_const (measurable_pi_apply 0)
  have hmm : Measurable (mask s) := by
    unfold mask
    exact measurable_const.sub (smoothTransition.continuous.measurable.comp (by fun_prop))
  refine energy_le_size hΔ ((hm.mul (measurable_const.sub hmm)).indicator hfm) (mul_nonneg hA hs)
    fun p => ?_
  let v := (1 + ‖p‖^2/4) ^ (-(3-Δ))
  have hp (t : ℝ) : ‖future.indicator (fun x => F x * (1 - mask s x)) (event.symm (t,p))‖ₑ ≤
      (Ioo 0 (s*‖p‖)).indicator (fun _ => ENNReal.ofReal (A * v)) t := by
    have h₀ : event.symm (t,p) 0 = t := congrArg Prod.fst (event.apply_symm_apply (t,p))
    have h₂ : |event.symm (t,p) 2| ≤ ‖p‖ := by
      have he : p 1 = event.symm (t,p) 2 := by
        have h := congrArg (fun q : ℝ × Plane => q.2 1) (event.apply_symm_apply (t,p))
        exact h.symm
      rw [← he]
      exact PiLp.norm_apply_le p 1
    by_cases ht : event.symm (t,p) ∈ future
    · rw [indicator_of_mem ht]
      have ht' : 0 < t := by rw [← h₀]; exact ht
      by_cases hl : t < s*‖p‖
      · rw [indicator_of_mem (show t ∈ Ioo 0 (s*‖p‖) from ⟨ht',hl⟩), Real.eNorm_of_nonneg
          (mul_nonneg (h.nonneg _) (sub_nonneg.mpr (mask_le _ _)))]
        refine ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right (h.nonneg _)
          (sub_le_self _ (mask_nonneg _ _))).trans ((h.le _).trans ?_))
        exact mul_le_mul_of_nonneg_left (weight_event_le (by linarith only [hΔ.2]) t p) hA
      · rw [mask_one ht, sub_self, mul_zero, eNorm_zero]
        · exact zero_le
        · rw [h₀]
          exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₂) hs).trans (not_lt.mp hl)
    · rw [indicator_of_notMem ht, eNorm_zero]
      exact zero_le
  refine (lintegral_mono hp).trans_eq ?_
  rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, sub_zero,
    ← ENNReal.ofReal_mul (mul_nonneg hA (rpow_nonneg (by positivity) _)), base]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
