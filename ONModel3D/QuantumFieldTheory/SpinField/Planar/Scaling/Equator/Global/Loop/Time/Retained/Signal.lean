module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Signal.Charges
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Reserve.Slope
import Mathlib.Tactic.Linarith

/-! Read both a hard slope and the quarter moment with one retained
power signal. Only the slope pays the inverse power at its lower cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Signal

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop UniqueCFT.Selection.WingMotion
open Time.Solo

variable {S : Finset Sweep.Site → ℝ} {M α p a β θ t : ℝ}

theorem slope (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (ha : 0 < α)
    (hy : Weighted α (straightLog S) t) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (ha' : a ∈ Ioc (0:ℝ) 1) :
    Weighted α (Probe.Straight.slope S a) t ∧
      smooth α (Probe.Straight.slope S a) t ≤ a^(-p) * smooth α (signal S (q p 1)) t := by
  have he : Probe.Straight.slope S a = signal S (retain (2*a)) := by
    funext u
    rw [Probe.Straight.Side.slope_profile hs hf ha'.1.le,Reserve.retained _ (mul_pos two_pos ha'.1),
      mul_div_cancel_left₀ _ two_ne_zero]
  rw [he]
  refine compare hs hf ha hy hp (retain_measurable measurable_const measurable_id)
    (B := 1) (fun θ _ => by rw [retain]; split <;> norm_num) ?_
  intro θ hθ
  rw [retain,mul_div_cancel_left₀ _ two_ne_zero,rpow_neg ha'.1.le,← div_eq_inv_mul,
    le_div_iff₀ (rpow_pos_of_pos ha'.1 p)]
  split
  · rename_i h
    rw [one_mul]
    exact lower hp.1 ha' h.le
  rw [zero_mul,q]
  exact le_min (rpow_nonneg (div_nonneg hθ.1.le zero_le_one) _) zero_le_one

theorem moment (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (ha : 0 < α)
    (hy : Weighted α (straightLog S) t) (hp : p ∈ Ioc (0:ℝ) (1/384)) :
    Weighted α (Probe.Straight.Edge.moment S) t ∧
      smooth α (Probe.Straight.Edge.moment S) t ≤ smooth α (signal S (q p 1)) t := by
  have he : Probe.Straight.Edge.moment S = signal S (q (1/4) 1) := by
    funext u
    simp only [Probe.Straight.Edge.moment,signal,q,div_one]
  rw [he]
  have hc := compare hs hf ha hy hp (C := 1) (B := 1)
    (q_measurable (measurable_const (a := (1/4:ℝ))) (measurable_const (a := (1:ℝ))) measurable_id)
    (fun _ h => q_bound (1/4) one_pos h) (fun _ h => by
      rw [one_mul,q,div_one]
      exact higher hp.1 (by linarith only [hp.2]) h.1)
  simpa only [one_mul,id_eq] using hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Signal
end
