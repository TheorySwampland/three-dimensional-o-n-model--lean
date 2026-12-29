module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Wing.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Limit
import Mathlib.Tactic.Linarith

/-! First send the common right wall to infinity at fixed depth. Only
then exhaust the lower half-plane, keeping the upper height fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing.Wing

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot (charge)
open Incidence

variable {S : Finset Sweep.Site → ℝ} {b R e T H A C : ℝ}

theorem right (hs : StripEntropy S b) (he : ExteriorMonotone S)
    (hr : 0 < R) (hp : 0 < e) (ha : 0 < A) (ht : e/A ≤ 1/100) (hH : e ≤ H)
    (hT : 0 < T) :
    (⨅ r, south S R e (R+2*A) r T) - (⨅ r, south S R e (R+3*A) r T) ≤
      W S T H 0 A (2*A) (Scale.Path.straight (e/A)) := by
  have h₁ : Tendsto (fun n : ℕ × ℕ => (n.1:ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun m => ?_)
    exact (eventually_ge_atTop (m,m)).mono fun _ h => h.1
  have h₂ : Tendsto (fun n : ℕ × ℕ => (n.2:ℝ) - (R+A)) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    obtain ⟨k,hk⟩ := exists_nat_gt (m + (R+A))
    filter_upwards [eventually_ge_atTop (k,k)] with n hn
    have h : (k:ℝ) ≤ n.2 := Nat.cast_le.mpr hn.2
    linarith only [h,hk]
  have hl := ((right_tendsto hs he R e (R+2*A) T).sub
    (right_tendsto hs he R e (R+3*A) T)).comp h₂
  have hH' := hp.trans_le hH
  have hg := (Scale.Path.straight_profile H (e/A)).1
  refine le_of_tendsto_of_tendsto hl (bill_limit hs hT hH' ha hg) ?_
  have hb := Advance.window_band T 0 A (2*A)
  have hh : Advance.band T 0 A (2*A) ⊆ Flux.window (T+0) := by
    intro z hz
    change |z.im| < T+0
    rw [abs_of_neg hz.1.2]
    linarith only [hz.1.1]
  have hu : Advance.band T 0 A (2*A) ⊆ Flux.window (T+H) := by
    intro z hz
    exact lt_of_lt_of_le (hh hz) (add_le_add le_rfl hH'.le)
  have hw : test R e A ⊆ Flux.window (T+H) := by
    intro z hz
    change |z.im| < T + H
    rw [abs_of_pos hz.2.2.1]
    linarith only [hT,hH,hz.2.2.2]
  filter_upwards [Flux.exhaust_cover hb hu,Flux.exhaust_cover hb hh,
    Flux.exhaust_cover (window_test ..) hw,h₁.eventually (eventually_gt_atTop (R+2*A))]
    with n hn hm hx h
  simp only [Function.comp_apply]
  rw [translate (H := H) hs ha hT hH' (by linarith only [h,hr])]
  exact finite_le hs ha hg (fits hp ha ht hH R) hn hm hx hT hH'

theorem le (hs : StripEntropy S b) (he : ExteriorMonotone S)
    (hr : 0 < R) (hp : 0 < e) (ha : 0 < A) (ht : e/A ≤ 1/100) (hH : e ≤ H)
    (hB : ∀ᶠ T in atTop, W S T H 0 A (2*A) (Scale.Path.straight (e/A)) ≤ C) :
    broad S R e (R+2*A) - broad S R e (R+3*A) ≤ C := by
  refine le_of_tendsto ((broad_tendsto hs he R e (R+2*A)).sub
    (broad_tendsto hs he R e (R+3*A))) ?_
  filter_upwards [hB,eventually_gt_atTop 0] with T hT hT'
  exact (right hs he hr hp ha ht hH hT').trans hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing.Wing
end
