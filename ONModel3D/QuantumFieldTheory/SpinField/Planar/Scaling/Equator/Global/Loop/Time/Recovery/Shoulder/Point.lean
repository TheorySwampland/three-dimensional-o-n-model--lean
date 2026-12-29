module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Shoulder.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Smooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The near and far contributions are charged to the identical cap
signal in the time-smoothed reading. No second time average enters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory Set Real StatisticalMechanics
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open NonGaussian (betaChi)
open Plane (entropy)
open Window (aperture)
open Solo (signal cap q near far error)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {α p z γ x θ ε : ℝ} {t : ℕ → ℝ}

namespace ShoulderFee

open UniqueCFT.Selection.WingMotion (charge_nonneg)

private theorem compare {S : Finset Sweep.Site → ℝ} {M B D : ℝ} {f : ℝ → ℝ}
    (hs : StripEntropy S M) (he : 0 < ε) (hm : Measurable f)
    (hb : ∀ θ ∈ Ioo 0 (π/2), |f θ| ≤ B)
    (hc : ∀ θ > 0, f θ ≤ D * cap p ε θ) (s : ℝ) :
    signal S f s ≤ D * signal S (cap p ε) s := by
  have hi := Solo.Profile.integrable hs (f := cap p ε)
    (Solo.cap_measurable measurable_const measurable_const measurable_id)
    (fun _ h => Solo.cap_bound p he h) s
  rw [signal,signal,← integral_const_mul]
  refine setIntegral_mono_on (Solo.Profile.integrable hs hm hb s) (hi.const_mul D)
    measurableSet_Ioo ?_
  intro θ hθ
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc θ hθ.1)
    (mul_nonneg zero_le_two (charge_nonneg hs (exp_pos s)
      ⟨hθ.1,hθ.2.trans_le (half_le_self pi_pos.le)⟩))

theorem both (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hp : p ∈ Ioc (0:ℝ) (1/384)) (hx : exp x ≤ 1/16) (s : ℝ) :
    smooth α (signal (entropy ν) (far (exp x))) s +
    smooth α (signal (entropy ν) (near (exp x))) s ≤
      4097 * smooth α (signal (entropy ν) (cap p (exp x))) s := by
  have he : exp x ∈ Ioc (0:ℝ) 1 := ⟨exp_pos _,hx.trans (by norm_num)⟩
  have hs := Plane.strip hν
  have hf := Plane.reflection hν
  have hi := Prefix.straight hν ha s
  have hh := Solo.cap_weighted hν ha p x s
  have h₁ := Solo.smooth_mono ha (Solo.Signal.weighted_far hs hf ha hi he) (hh.scale 4096)
    (compare hs he.1 (Solo.far_measurable measurable_const measurable_id)
      (fun _ => Solo.far_bound he) (fun _ => remote hp he.1))
  have h₂ := Solo.smooth_mono ha (Solo.Signal.weighted_near hs hf ha hi he) (hh.scale 1)
    (compare hs he.1 (Solo.near_measurable measurable_const measurable_id)
      (fun _ => Solo.near_bound he) (fun _ he' => by rw [one_mul]; exact close hp he he'))
  rw [Solo.smooth_scale] at h₁ h₂
  linarith only [h₁,h₂]

theorem cap_paid (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hp : 0 < p) (hx : exp x ≤ 1/16) (j : ℕ) (s : ℝ) :
    p * smooth α (signal (entropy ν) (cap p (exp x))) s ≤
      Drift.reading (entropy ν) α p j x s := by
  have hw := smooth_nonneg ha (Solo.work_positive hν hp hx) s
  exact le_add_of_nonneg_left (add_nonneg (mul_nonneg (by positivity) (abs_nonneg _))
    (mul_nonneg pi_pos.le hw))

end ShoulderFee

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
end
