module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Belt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Power
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Test the three free margins of a rectangle simultaneously.
The constants are independent of the physical size and temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim

open Filter MeasureTheory Set Real
open Equator.Rim hiding wide slit
open Equator.Arm.Slot.Step.Jump
open Equator.Loop.Time.Light (remaining belt)

variable {W H w h C d : ℝ}

theorem one_large (b : Sheet.Block) (ha : Amplitude) (a : Panels C d)
    (hw : 0 < w) (hh : 0 < h) (hW : w < W) (hH : h < H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℝ in atTop, ∀ β : Length.Band,
      Flat.one (entropy β) (N*W) (N*H) (N*w) (N*h) ≤ K := by
  obtain ⟨δ,B,hδ,hB,he⟩ := large_power b ha a le_rfl (by norm_num) (show (0:ℝ) < 1 by norm_num)
  let q := min δ (1/8000)
  have hq : 0 < q := lt_min hδ (by norm_num)
  have hu : q ≤ 1/8000 := min_le_right ..
  obtain ⟨D,c,_,hc,hc'⟩ := Surface.Region.estimate b ha hq
  let s := min ((W-w)/2) ((H-h)/2)
  let R := max W H
  have hs : 0 < s := lt_min (by linarith only [hW]) (by linarith only [hH])
  have hx : w+2*s ≤ W := by linarith only [show s ≤ (W-w)/2 from min_le_left ..]
  have hy : h+2*s ≤ H := by linarith only [show s ≤ (H-h)/2 from min_le_right ..]
  have hwR : W ≤ R := le_max_left ..
  have hhR : H ≤ R := le_max_right ..
  have hsR : s ≤ R := by linarith only [hw,hs,hx,hwR]
  refine ⟨3*(c*(R/s)^2)+(Fintype.card Bool:ℝ)*B,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (D/s)] with N hN hD β
  have hd := (div_le_iff₀ hs).mp hD
  have hNs := mul_pos hN hs
  obtain ⟨u⟩ := belt hq hu hNs (mul_pos hN hw) (mul_pos hN hh)
    (by linarith only [mul_le_mul_of_nonneg_left hx hN.le])
    (by linarith only [mul_le_mul_of_nonneg_left hy hN.le])
    (mul_le_mul_of_nonneg_left hwR hN.le) (mul_le_mul_of_nonneg_left hhR hN.le)
  have main := belt_price u β (strip β).translate hNs hq hu
    (Flat.window_bar ..) (Flat.window_bottom ..) (Flat.window_room ..)
    (hc' β _ _ hNs hd (mul_le_mul_of_nonneg_left hsR hN.le) u.o)
  have hr : 0 < ρ*(N*s) := by unfold ρ; positivity
  have hg := he β _ _ hr (mul_pos hq hr)
    (mul_le_mul_of_nonneg_right (show q ≤ δ from min_le_left ..) hr.le)
  rw [Real.rpow_zero,mul_one,show (1:ℝ)/8*(ρ*(N*s)) = ρ*(N*s)/8 by ring] at hg
  rw [remaining,mul_div_mul_left _ _ hN.ne'] at main
  exact main.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)))

theorem one_thin (b : Sheet.Block) (ha : Amplitude) (a : Panels C d) (hw : 0 < w) (hW : w < W)
    {γ : ℝ} (hγ : γ < 1) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ (β : Length.Band) (h N : ℝ), 0 < h → h ≤ δ*W → 0 < N →
      Flat.one (entropy β) (N*W) (N*W) (N*w) (N*h) ≤ K*(h/W)^γ := by
  have hW' := hw.trans hW
  obtain ⟨δ,K,hδ,hK,he⟩ := power b ha a (div_pos hw hW') ((div_lt_one hW').mpr hW) hγ
  refine ⟨δ,K,hδ,hK,?_⟩
  intro β h N hh hδh hN
  have hr := he β (N*W) (N*h) (mul_pos hN hW') (mul_pos hN hh)
    (by linarith only [mul_le_mul_of_nonneg_left hδh hN.le])
  rw [← mul_assoc,mul_right_comm,div_mul_cancel₀ _ hW'.ne',mul_comm w,
    mul_div_mul_left _ _ hN.ne'] at hr
  exact hr


theorem bounds (b : Sheet.Block) (ha : Amplitude) (p : Panels C d)
    {β : ℕ → Length.Band} {t : ℕ → ℝ} {U : Ultrafilter ℕ} (ht : Tendsto t U atTop) :
    Room.Bounds β t U where
  large := by
    intro w h W D hw hh hW hD
    obtain ⟨K,hK,hk⟩ := one_large b ha p hw hh hW hD
    refine ⟨K,hK,fun r hr => ?_⟩
    filter_upwards [((tendsto_exp_atTop.comp ht).atTop_mul_const hr).eventually hk] with i hi
    simpa only [Function.comp_apply,mul_assoc] using hi (β i)
  thin := by
    intro w W hw hW
    obtain ⟨δ,K,hδ,hK,hk⟩ := one_thin b ha p hw hW (show (1:ℝ)/2 < 1 by norm_num)
    refine ⟨δ,K,hδ,hK,fun h hh hδh r hr => .of_forall fun i => ?_⟩
    simpa only [mul_assoc] using hk (β i) h (exp (t i)*r) hh hδh (mul_pos (exp_pos _) hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim
end
