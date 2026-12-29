module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Tail
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! A local area bound for the small sections and the straight test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Area

open MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot Arm.Slot.Step Arm.Slot.Step.Jump

variable {S : Finset Sweep.Site → ℝ} {M q r : ℝ}

private theorem area_le {X : Set ℂ} (o : ℂ) (hr : 0 < r)
    (h : ∀ z ∈ X, ‖z-o‖ ≤ r) : volume.real X ≤ 4*r^2 := by
  have he : X ⊆ Metric.closedBall o r := by
    intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact h z hz
  refine (measureReal_mono he (isCompact_closedBall o r).measure_lt_top.ne).trans ?_
  rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le,ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]
  exact mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg _)

theorem charge_le (hs : StripEntropy S M) {X C T : Set ℂ}
    (hx : Sweep.Window X) (hc : Sweep.Window C) (ht : Sweep.Window T)
    (o : ℂ) (hr : 0 < r) (h : ∀ z ∈ X, ‖z-o‖ ≤ r) :
    Arm.Slot.charge S X C T ≤ 8 * |M| * r^2 := by
  rw [Arm.Slot.charge_eq S hx hc ht,union_assoc]
  have h₁ := (abs_le.mp (increment hs.site hx hc)).2
  have h₂ := (abs_le.mp (increment hs.site hx (hc.union ht))).1
  have hh := mul_le_mul_of_nonneg_right (area_le o hr h) (abs_nonneg M)
  linarith only [h₁,h₂,hh,mul_le_mul_of_nonneg_left (le_abs_self M) (measureReal_nonneg
    (μ := volume) (s := X))]

theorem G_le (hs : StripEntropy S M) (hr : 0 < r) (_hq : 0 < q) (hu : q ≤ 1) :
    G S r (r/8) (q*r) ≤ 8 * |M| * r^2 := by
  have h : Flat.bar (r/8) (q*r) ⊆ strip r (-(r/8)) (r/8) := by
    rintro z ⟨hx,hy,hz⟩
    refine ⟨?_,abs_lt.mp hx⟩
    rw [abs_of_nonneg hy]
    exact hz.trans_le (mul_le_of_le_one_left hr.le hu)
  have ha : volume.real (Flat.bar (r/8) (q*r)) ≤ 4*r^2 := by
    refine (measureReal_mono h (window_strip ..).bounded.measure_lt_top.ne).trans ?_
    rw [strip_area hr.le (by linarith)]
    linarith only [sq_nonneg r]
  have hx := Flat.window_bar (r/8) (q*r)
  have hb := (abs_le.mp (increment hs.site hx (Flat.window_bottom r r))).2
  have ht := (abs_le.mp (increment hs.site hx ((Flat.window_top r r).sdiff hx))).2
  unfold G Flat.one Buffer.price
  linarith only [hb, ht,mul_le_mul_of_nonneg_right ha (abs_nonneg M),
    mul_le_mul_of_nonneg_left (le_abs_self M) (measureReal_nonneg
      (μ := volume) (s := Flat.bar (r/8) (q*r)))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Area
end
