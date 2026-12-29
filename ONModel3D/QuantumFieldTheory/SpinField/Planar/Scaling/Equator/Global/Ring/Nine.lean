module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Nine.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Nine.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Port.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Arbitrarily occupied neighbours of a central rectangle

Work in the complete pure volume, including its exterior. Use the
smaller side to size the ports and the larger scale for separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring

open Filter MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics
open NonGaussian (betaChi)
open Grid Rim

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {κ : ℝ}

private theorem aspect {w h : ℝ} (hk : 1 ≤ κ) (hw : 0 < w) (hh : 0 < h)
    (hwh : w ≤ κ*h) (hhw : h ≤ κ*w) :
    w ≤ κ*min w h ∧ h ≤ κ*min w h := by
  rcases le_total w h with he|he
  · rw [min_eq_left he]
    exact ⟨le_mul_of_one_le_left hw.le hk,hhw⟩
  rw [min_eq_right he]
  exact ⟨hwh,le_mul_of_one_le_left hh.le hk⟩

theorem nine (hν : IsFreeBoundaryState betaChi ν) (hk : 1 ≤ κ) :
    ∃ K : ℝ, 0 ≤ K ∧ Nine (Plane.entropy ν) κ K := by
  classical
  obtain ⟨δ,B,hδ,hB,he⟩ := Rim.bound hν le_rfl (by norm_num) (show (0:ℝ) < 1 by norm_num)
  let q := min δ (1/8000)
  have hq : 0 < q := lt_min hδ (by norm_num)
  have hu : q ≤ 1/8000 := min_le_right ..
  obtain ⟨D,c,hD,hc,hh⟩ := Region.estimate hq
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  let M := Plane.entropy ν {0}
  refine ⟨max (8 * |M| * (κ*(D+1))^2) (3*(c*κ^2)+8*B),by positivity,?_⟩
  intro w h hw hv hwv hvw b hb
  let s := min w h
  have hs : 0 < s := lt_min hw hv
  have h₁ : s ≤ w := min_le_left ..
  have h₂ : s ≤ h := min_le_right ..
  obtain ⟨h₃,h₄⟩ := aspect hk hw hv hwv hvw
  rcases le_or_gt D s with hd|hd
  · let u := Grid.belt hq hu hs h₁ h₂ h₃ h₄ hb
    have hR : s ≤ κ*s := le_mul_of_one_le_left hs.le hk
    have hmain := u.mean hν (Plane.strip hν).translate hs hq hu
      (window_center w h) (window_cells w h b) (window_center (3*w) (3*h))
      (hh s (κ*s) hs hd hR u.o)
    have hr : 0 < ρ*s := by unfold ρ; positivity
    have hg := he _ _ hr (mul_pos hq hr)
      (mul_le_mul_of_nonneg_right (show q ≤ δ from min_le_left ..) hr.le)
    rw [Real.rpow_zero,mul_one,show (1:ℝ)/8*(ρ*s) = ρ*s/8 by ring] at hg
    rw [mul_div_cancel_right₀ _ hs.ne'] at hmain
    refine hmain.trans (le_max_of_le_right (add_le_add le_rfl ?_))
    exact (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast key_card b) hB)
  · have hle : κ*s ≤ κ*(D+1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hd]) hk'.le
    exact le_max_of_le_left (small (Plane.strip hν) (by positivity)
      (h₃.trans hle) (h₄.trans hle) (window_cells ..)
      ((window_center ..).sdiff ((window_center ..).union (window_cells ..))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring
end
