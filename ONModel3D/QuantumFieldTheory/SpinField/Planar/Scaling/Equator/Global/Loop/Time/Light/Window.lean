module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Port.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A uniform cost of a rectangular test with three free margins

The two ends of the cut use the same scale. Its height and the width of
the test have no prescribed ratio. For square rooms the end estimate
itself supplies the vanishing cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light

open Filter MeasureTheory Set
open StatisticalMechanics
open NonGaussian (betaChi)
open Rim Arm.Slot.Step.Jump

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {W H w h : ℝ}

private theorem remaining (W H w h : ℝ) :
    Flat.room W H \ (Flat.bar w h ∪ Flat.bottom W H) =
      Flat.top W H \ Flat.bar w h := by
  ext z
  simp only [Set.mem_sdiff,Set.mem_union,Flat.bottom,Flat.top,mem_inter_iff,mem_ofPred_eq]
  constructor
  · exact fun ⟨hr,hn⟩ => ⟨⟨hr,le_of_not_gt fun hl => hn (.inr ⟨hr,hl⟩)⟩,
      fun hb => hn (.inl hb)⟩
  rintro ⟨⟨hr,hh⟩,hn⟩
  exact ⟨hr,fun hu => hu.elim hn (fun he => hh.not_gt he.2)⟩

theorem one_large (hν : IsFreeBoundaryState betaChi ν)
    (hw : 0 < w) (hh : 0 < h) (hW : w < W) (hH : h < H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℝ in atTop,
      Flat.one (Plane.entropy ν) (N*W) (N*H) (N*w) (N*h) ≤ K := by
  obtain ⟨δ,B,hδ,hB,he⟩ := Rim.bound hν le_rfl (by norm_num) (show (0:ℝ) < 1 by norm_num)
  let q := min δ (1/8000)
  have hq : 0 < q := lt_min hδ (by norm_num)
  have hu : q ≤ 1/8000 := min_le_right ..
  obtain ⟨D,c,_,hc,hc'⟩ := Region.estimate hq
  let s := min ((W-w)/2) ((H-h)/2)
  let R := max W H
  have hs : 0 < s := lt_min (by linarith only [hW]) (by linarith only [hH])
  have hx : w+2*s ≤ W := by linarith only [show s ≤ (W-w)/2 from min_le_left ..]
  have hy : h+2*s ≤ H := by linarith only [show s ≤ (H-h)/2 from min_le_right ..]
  have hwR : W ≤ R := le_max_left ..
  have hhR : H ≤ R := le_max_right ..
  have hsR : s ≤ R := by linarith only [hw,hs,hx,hwR]
  refine ⟨3*(c*(R/s)^2)+(Fintype.card Bool:ℝ)*B,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (D/s)] with N hN hD
  have hd := (div_le_iff₀ hs).mp hD
  have hNs := mul_pos hN hs
  obtain ⟨u⟩ := belt hq hu hNs (mul_pos hN hw) (mul_pos hN hh)
    (by linarith only [mul_le_mul_of_nonneg_left hx hN.le])
    (by linarith only [mul_le_mul_of_nonneg_left hy hN.le])
    (mul_le_mul_of_nonneg_left hwR hN.le) (mul_le_mul_of_nonneg_left hhR hN.le)
  have main := u.mean hν (Plane.strip hν).translate hNs hq hu
    (Flat.window_bar ..) (Flat.window_bottom ..) (Flat.window_room ..)
    (hc' _ _ hNs hd (mul_le_mul_of_nonneg_left hsR hN.le) u.o)
  have hr : 0 < ρ*(N*s) := by unfold ρ; positivity
  have hg := he _ _ hr (mul_pos hq hr)
    (mul_le_mul_of_nonneg_right (show q ≤ δ from min_le_left ..) hr.le)
  rw [Real.rpow_zero,mul_one,show (1:ℝ)/8*(ρ*(N*s)) = ρ*(N*s)/8 by ring] at hg
  rw [remaining,mul_div_mul_left _ _ hN.ne'] at main
  exact main.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)))

theorem one_thin (hν : IsFreeBoundaryState betaChi ν) (hw : 0 < w) (hW : w < W)
    {a : ℝ} (ha : a < 1) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ h N : ℝ, 0 < h → h ≤ δ*W → 0 < N →
      Flat.one (Plane.entropy ν) (N*W) (N*W) (N*w) (N*h) ≤ K*(h/W)^a := by
  have hW' := hw.trans hW
  obtain ⟨δ,K,hδ,hK,he⟩ := Rim.power hν (div_pos hw hW') ((div_lt_one hW').mpr hW) ha
  refine ⟨δ,K,hδ,hK,?_⟩
  intro h N hh hδh hN
  have hr := he (N*W) (N*h) (mul_pos hN hW') (mul_pos hN hh)
    (by linarith only [mul_le_mul_of_nonneg_left hδh hN.le])
  rw [← mul_assoc,mul_right_comm,div_mul_cancel₀ _ hW'.ne',mul_comm w,
    mul_div_mul_left _ _ hN.ne'] at hr
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light
end
