module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare the long rim reading with the two endpoint pressures at
the same radii and under the same time cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Recover

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open UniqueCFT.Geometry (Observed angleWidth angleWidth_pos)

/-- The long part of the two rim arcs in the normalization of the junction. -/
def longRim (S : Finset Sweep.Site → ℝ) (a R r : ℝ) :=
  16*((R+r)*r) * Probe.long (Probe.rim S (R+r) r a)

variable {S : Finset Sweep.Site → ℝ} {M a T s : ℝ} {n : ℕ} {ρ : ProbabilityMeasure ℝ}

private theorem range : 0 ≤ 3*angleWidth ∧ 3*angleWidth ≤ 4*angleWidth ∧
    4*angleWidth = π/2 := by
  refine ⟨mul_nonneg (by norm_num) angleWidth_pos.le,by linarith only [angleWidth_pos],?_⟩
  unfold angleWidth
  ring

private theorem point_bounds {R r : ℝ} (hs : StripEntropy S M) (h : Gap (R+r) r)
    (ha : a ∈ Icc 0 (π/2)) :
    Quiet.pointRim S (3*angleWidth) a R r ≤ longRim S a R r ∧
      longRim S a R r ≤ Quiet.pointRim S (π/2) a R r := by
  obtain ⟨hl,hm,hu⟩ := range
  let f := Probe.rim S (R+r) r a
  have ho : MonotoneOn f (Icc 0 (π/2)) := Probe.rim_mono h hs ha
  have hsub : Icc (3*angleWidth) (4*angleWidth) ⊆ Icc 0 (π/2) := Icc_subset_Icc hl hu.le
  have hi : IntervalIntegrable f volume (3*angleWidth) (4*angleWidth) := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le hm]
    exact ho.mono hsub
  have h₁ := intervalIntegral.integral_mono_on hm intervalIntegrable_const hi
    (fun u hy => ho ⟨hl,hm.trans hu.le⟩ (hsub hy) hy.1)
  have h₂ := intervalIntegral.integral_mono_on hm hi intervalIntegrable_const
    (fun u hy => ho (hsub hy) ⟨by positivity,le_rfl⟩ ((hsub hy).2))
  rw [intervalIntegral.integral_const,smul_eq_mul,
    show 4*angleWidth-3*angleWidth = angleWidth by ring] at h₁ h₂
  have hcoef : 0 ≤ 16*((R+r)*r) := mul_nonneg (by norm_num) (mul_pos h.large h.pos).le
  exact ⟨mul_le_mul_of_nonneg_left h₁ hcoef,mul_le_mul_of_nonneg_left h₂ hcoef⟩

theorem long_observed (hs : StripEntropy S M) (ha : a ≤ π/2)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (T s : ℝ) :
    Observed (Probe.product ρ T) (fun z => longRim S a (Probe.inner s z) (Probe.scale s z)) := by
  have hr := Probe.observed_scale ρ T s
  have hd := (Probe.observed_inner hρ T s).add hr
  refine ((Observed.const _ 16).mul (hd.mul hr)).mul ?_
  exact Probe.observed_interval (g := fun z => Probe.rim S (Probe.inner s z+Probe.scale s z)
    (Probe.scale s z) a) range.2.1 (Probe.rim_observed hs (hd.measurable.comp measurable_fst)
      (hr.measurable.comp measurable_fst) measurable_snd ha)

theorem test_rim (hs : StripEntropy S M) (ha : a ∈ Icc 0 (π/2))
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (T s : ℝ) (n : ℕ) :
    Probe.test ρ T n s (Quiet.pointRim S (3*angleWidth) a) ≤ Probe.test ρ T n s (longRim S a) ∧
      Probe.test ρ T n s (longRim S a) ≤ Probe.test ρ T n s (Quiet.pointRim S (π/2) a) := by
  have hr := Probe.observed_scale ρ T s
  have hd := (Probe.observed_inner hρ T s).add hr
  have ho (u : ℝ) : Observed (Probe.product ρ T)
      (fun z => Quiet.pointRim S u a (Probe.inner s z) (Probe.scale s z)) :=
    ((Observed.const _ 16).mul (hd.mul hr)).mul ((Observed.const _ angleWidth).mul
      (Probe.rim_observed hs hd.measurable hr.measurable measurable_const ha.2))
  have hlong := long_observed hs ha.2 hρ T s
  have hb := (Probe.gap hρ T s).mono fun _ h => point_bounds hs h ha
  exact ⟨Probe.mean_mono (ho _) hlong (hb.mono fun _ h => h.1) n,
    Probe.mean_mono hlong (ho _) (hb.mono fun _ h => h.2) n⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Recover
end
