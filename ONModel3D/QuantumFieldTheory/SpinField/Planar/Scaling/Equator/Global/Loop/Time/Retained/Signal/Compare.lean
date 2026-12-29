module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Smooth
import Mathlib.Tactic.Positivity

/-! Compare a bounded angular test with the retained power profile
before smoothing. All time integrability comes from the actual
straight reading at the same time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Signal

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop UniqueCFT.Selection.WingMotion
open Time.Solo

variable {S : Finset Sweep.Site → ℝ} {M α p a β θ t : ℝ}

theorem weighted (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (ha : 0 < α)
    (hy : Weighted α (straightLog S) t) (_hp : p ∈ Ioc (0:ℝ) (1/384)) :
    Weighted α (signal S (q p 1)) t ∧ 0 ≤ smooth α (signal S (q p 1)) t := by
  refine ⟨Solo.Signal.weighted hs hf ha hy
    (q_measurable measurable_const measurable_const measurable_id) (fun _ h => q_bound p one_pos h),
    smooth_nonneg ha (Profile.nonneg hs (fun θ hθ => ?_)) t⟩
  exact le_min (rpow_nonneg (div_nonneg hθ.1.le zero_le_one) _) zero_le_one

theorem compare (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (ha : 0 < α)
    (hy : Weighted α (straightLog S) t) (hp : p ∈ Ioc (0:ℝ) (1/384))
    {B C : ℝ} {f : ℝ → ℝ} (hm : Measurable f)
    (hb : ∀ θ ∈ Ioo (0:ℝ) (π/2), |f θ| ≤ B)
    (hc : ∀ θ ∈ Ioo (0:ℝ) (π/2), f θ ≤ C * q p 1 θ) :
    Weighted α (signal S f) t ∧
      smooth α (signal S f) t ≤ C * smooth α (signal S (q p 1)) t := by
  have hw := Solo.Signal.weighted hs hf ha hy hm hb
  have hq := (weighted hs hf ha hy hp).1
  have ht : Weighted α (fun s => C * signal S (q p 1) s) t := by
    simpa only [Weighted,mul_left_comm (timeKernel α _) C] using Integrable.const_mul hq C
  refine ⟨hw,?_⟩
  rw [← smooth_scale]
  refine smooth_mono ha hw ht fun u => ?_
  rw [signal,signal,← integral_const_mul]
  have hi := Profile.integrable hs (q_measurable measurable_const measurable_const measurable_id)
    (fun _ h => q_bound p one_pos h) u
  refine setIntegral_mono_on (Profile.integrable hs hm hb u) (hi.const_mul C) measurableSet_Ioo ?_
  intro θ hθ
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc θ hθ)
    (mul_nonneg zero_le_two (charge_nonneg hs (exp_pos u)
      ⟨hθ.1,hθ.2.trans_le (half_le_self pi_pos.le)⟩))

theorem lower (hp : 0 < p) (ha : a ∈ Ioc (0:ℝ) 1) (ht : a ≤ θ) :
    a^p ≤ q p 1 θ := by
  rw [q,div_one]
  exact le_min (rpow_le_rpow ha.1.le ht hp.le) (rpow_le_one ha.1.le ha.2 hp.le)

theorem higher (hp : 0 < p) {d : ℝ} (hd : p ≤ d) (ht : 0 < θ) :
    min (θ^d) 1 ≤ q p 1 θ := by
  rw [q,div_one]
  apply le_min _ (min_le_right ..)
  rcases le_total θ 1 with h|h
  · exact (min_le_left _ _).trans (rpow_le_rpow_of_exponent_ge ht h hd)
  exact (min_le_right _ _).trans (one_le_rpow h hp.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Signal
end
