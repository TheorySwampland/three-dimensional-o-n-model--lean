module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Area.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Tail.Window
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith

/-! Scale the shared window back to the normalized local grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Area

open Set Metric Biarc
open Latitude (belt widths)
open Refined.Cell (envelope)
open Loop (patch)
open Loop.Ratio (radius)
open scoped Pointwise

variable {A h L l a b s C R θ κ : ℝ} {p z y : ℂ} {f k : Frame}
    {F E U V W : Set ℂ} {n : ℕ}

theorem window (hL : L ∈ Ioc (0:ℝ) (1/10^80)) (hc : C*h ≤ L/2)
    (hC : 1 ≤ C) (hh : 0 < h) (hd : (2000*L)^4 ≤ h^3) (ht : 2*C*(2000*L) ≤ 1)
    (hs : s ∈ Icc (1/2:ℝ) 4) (hk : κ ∈ Ioo (1:ℝ) 2)
    (he : E ⊆ Physical.hull κ) (hp : s • E \ s • F ⊆ closedBall p (2*L))
    (hn : (s • E \ s • F).Nonempty) :
    ∃ R q, Tail.Window C h R q κ ∧ R ≤ 2000*L ∧
      s • ball q R = ball p (1000*L) ∧ E \ F ⊆ closedBall q (R/20) := by
  have hs' : 0 < s := by linarith only [hs.1]
  let R := 1000*L/s
  let q := s⁻¹ • p
  have hr : s * R = 1000*L := mul_div_cancel₀ _ hs'.ne'
  have hq : s • q = p := smul_inv_smul₀ hs'.ne' _
  have hR : 0 < R := div_pos (mul_pos (by norm_num) hL.1) hs'
  have h₁ : R ≤ 2000*L := by linarith only [hr,mul_le_mul_of_nonneg_right hs.1 hR.le]
  have h₂ : L ≤ R := by linarith only [hr,mul_le_mul_of_nonneg_right hs.2 hR.le,hL.1]
  rw [← smul_set_sdiff₀ hs'.ne'] at hp hn
  have hb : E \ F ⊆ closedBall q (R/20) := by
    have hi : s • (E \ F) ⊆ s • closedBall q (R/20) := by
      rw [smul_closedBall' hs'.ne',Real.norm_of_nonneg hs'.le,hq,← mul_div_assoc,hr]
      exact hp.trans (closedBall_subset_closedBall (by linarith only [hL.1]))
    intro w hw
    obtain ⟨y,hy,heq⟩ := hi (show s • w ∈ s • (E \ F) from ⟨w,hw,rfl⟩)
    have hyw : y = w := by
      have hg := congrArg (fun u : ℂ => s⁻¹ • u) heq
      simpa only [inv_smul_smul₀ hs'.ne'] using hg
    exact hyw ▸ hy
  refine ⟨R,q,⟨hC,hh,⟨hR,by linarith only [h₁,hL.2]⟩,
    (pow_le_pow_left₀ hR.le h₁ 4).trans hd,by linarith only [hc,h₂],
    (mul_le_mul_of_nonneg_left h₁ (by linarith only [hC])).trans ht,?_,hk⟩,h₁,?_,hb⟩
  · obtain ⟨_,w,hw,_⟩ := hn
    have hw' := (mem_ball_zero_iff.mp (he hw.1)).trans (Cell.hull_small hk)
    have hu := dist_triangle q w 0
    rw [dist_zero_right,dist_zero_right,dist_comm q w] at hu
    linarith only [hu,hw',mem_closedBall.mp (hb hw),h₁,hL.2]
  rw [smul_ball hs'.ne',Real.norm_of_nonneg hs'.le,hq,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Area
end
