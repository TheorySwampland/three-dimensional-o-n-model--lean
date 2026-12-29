module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Raw
import Mathlib.Tactic.Linarith

/-! The long pressure difference is trapped between the same
two fixed test angles, independently of the cap cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter MeasureTheory Real Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Geometry (Observed angleWidth angleWidth_pos)
open Loop.Probe

variable {S : Finset Sweep.Site → ℝ} {ρ : ProbabilityMeasure ℝ} {t : ℕ → ℝ}
    {M R r T a : ℝ} {n : ℕ}

private theorem long_window (hs : StripEntropy S M) (h : ArcLoop.Gap (R+r) r)
    (ha : a ∈ Icc 0 (π/2)) :
    central S R r 0 - central S R r a ∈ Icc
      (pointRim S (3*angleWidth) a R r) (pointRim S (π/2) a R r) := by
  have h₁ : 0 ≤ 3*angleWidth := by linarith only [angleWidth_pos]
  have h₂ : 4*angleWidth ≤ π/2 := by unfold angleWidth; linarith only
  have h₃ : 3*angleWidth ≤ 4*angleWidth := by linarith only [angleWidth_pos]
  have hf := band_integrable h hs (le_refl 0) (le_refl π) pi_pos.le h₁ h₂ h₃
  have hc := band_integrable h hs ha.1 (sub_le_self _ ha.1)
    (by linarith only [ha.2]) h₁ h₂ h₃
  have ht : central S R r 0 - central S R r a =
      16*((R+r)*r) * long (rim S (R+r) r a) := by
    rw [central,central,← mul_sub,sub_zero]
    unfold long rim
    rw [intervalIntegral.integral_sub hf hc]
  rw [ht,pointRim,pointRim]
  have hp : 0 ≤ 16*((R+r)*r) := mul_nonneg (by norm_num) (mul_pos h.large h.pos).le
  have hm := rim_mono h hs ha
  have hi : IntervalIntegrable (rim S (R+r) r a) volume (3*angleWidth) (4*angleWidth) := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le h₃]
    exact hm.mono (Icc_subset_Icc h₁ h₂)
  have hl := intervalIntegral.integral_mono_on h₃
    (intervalIntegrable_const (c := rim S (R+r) r a (3*angleWidth))) hi
    (fun _ hx => hm ⟨h₁,h₃.trans h₂⟩ (Icc_subset_Icc h₁ h₂ hx) hx.1)
  have hu := intervalIntegral.integral_mono_on h₃ hi
    (intervalIntegrable_const (c := rim S (R+r) r a (π/2)))
    (fun _ hx => hm (Icc_subset_Icc h₁ h₂ hx) ⟨(half_pos pi_pos).le,le_rfl⟩ (hx.2.trans h₂))
  rw [intervalIntegral.integral_const,smul_eq_mul,
    show 4*angleWidth-3*angleWidth = angleWidth by ring] at hl hu
  exact ⟨mul_le_mul_of_nonneg_left hl hp,mul_le_mul_of_nonneg_left hu hp⟩

theorem first (hs : StripEntropy S M)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (ha : a ∈ Icc 0 (π/2))
    (i : ℕ) {b C : ℝ}
    (hl : |test ρ T n (t i) (pointRim S (3*angleWidth) a) -
      test ρ T n (t i) (shoulders S b a)| ≤ C*a)
    (hu : |test ρ T n (t i) (pointRim S (π/2) a) -
      test ρ T n (t i) (shoulders S b a)| ≤ C*a) :
    |middle S ρ T n t a i - (middle S ρ T n t 0 i + test ρ T n (t i) (shoulders S b a))| ≤ C*a := by
  have hR := observed_inner hρ T (t i)
  have hr := observed_scale ρ T (t i)
  have hd := hR.add hr
  have hobs (u : ℝ) :
      Observed (product ρ T) (fun z => pointRim S u a (inner (t i) z) (scale (t i) z)) :=
    ((Observed.const _ 16).mul (hd.mul hr)).mul ((Observed.const _ angleWidth).mul
      (rim_observed hs hd.measurable hr.measurable measurable_const ha.2))
  have h₀ := central_observed hs hR hr (half_pos pi_pos).le
  have h₁ := central_observed hs hR hr ha.2
  have hw := (gap hρ T (t i)).mono fun _ hz => long_window hs hz ha
  have h₂ := mean_mono (hobs (3*angleWidth)) (h₀.sub h₁) (hw.mono fun _ hz => hz.1) n
  have h₃ := mean_mono (h₀.sub h₁) (hobs (π/2)) (hw.mono fun _ hz => hz.2) n
  rw [mean_sub h₀ h₁] at h₂ h₃
  unfold middle test
  unfold test at hl hu
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hl).1,(abs_le.mp hu).2,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
