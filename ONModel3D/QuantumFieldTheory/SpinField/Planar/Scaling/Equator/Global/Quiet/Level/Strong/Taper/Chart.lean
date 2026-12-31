module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Rim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two interior and exterior witnesses and exact seams
verify the chart conditions for every positive displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


open Strong.Opening (inset Chart)

theorem mk_sq (x y : ℝ) : ‖(⟨x,y⟩ : ℂ)‖^2 = x^2 + y^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq,sq]

namespace Wide

variable (h : Wide p b)

include h

theorem inside :
    ∃ z : ℂ, b < distance p z ∧ 8*b ≤ |cut p b z| := by
  let z : ℂ := ⟨0,-(p/4)⟩
  have hn : ‖z‖ = p/4 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (div_nonneg h.size.1.le (by norm_num))).mp ?_
    unfold z
    rw [mk_sq]
    ring
  have hle : ‖z‖ ≤ p := by linarith only [hn,h.size.1]
  refine ⟨z,?_,?_⟩
  · rw [signed h.size hle,lt_sub_iff_add_lt]
    have hs := h.size
    have hm := (sq_lt_sq₀ (add_nonneg h.pos.le (span_pos hs).le)
      (show 0 ≤ dist z (pole p 1) from dist_nonneg))
    apply hm.mp
    rw [dist_pole p abs_one,hn,show z.im = -(p/4) from rfl]
    have hu : b+2*span p ≤ 1 := by
      linarith only [h.room,hs.2,span_le hs]
    linarith only [mul_le_mul_of_nonneg_right hu h.pos.le,
      mul_le_mul_of_nonneg_right (height_mem hs).1 hs.1.le,
      mul_le_mul_of_nonneg_right (short hs) hs.1.le,h.room,h.pos]
  have hbox : box p b z ≤ -(200000*b) := by
    unfold box
    rw [show z.re = 0 from rfl,abs_zero,show z.im = -(p/4) from rfl,abs_neg,
      abs_of_pos (div_pos h.size.1 (by norm_num))]
    exact max_le (by linarith only [h.positive,h.pos]) (by linarith only [h.room,h.pos])
  have hc : cut p b z < -(120*b) := soften_upper h.pos hbox
  exact (show 8*b ≤ -(cut p b z) by linarith only [h.pos,hc]).trans (neg_le_abs _)

theorem outside :
    ∃ z : ℂ, distance p z ≤ 0 ∧ |cut p b z| < 110*b := by
  let z : ℂ := (center p b : ℝ)
  have hc : 0 < center p b := by linarith only [h.positive,h.pos]
  have hn : ‖z‖ ≤ p := by
    rw [show z = ↑(center p b) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    exact h.center_le
  refine ⟨z,?_,soften_small h.pos ?_⟩
  · rw [signed h.size hn,sub_nonpos,← sq_le_sq₀ dist_nonneg (span_pos h.size).le,
      dist_pole p abs_one,show z.im = 0 from rfl]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2]
  unfold box
  rw [show z.re = center p b from rfl,show z.im = 0 from rfl,abs_of_pos hc,
    abs_zero,sub_self,max_eq_left (by linarith only [h.size.1] : 0-p/2 ≤ 0),abs_zero]
  linarith only [h.pos]

open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum Cyclic chargeAt join Apart)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {T d C : ℝ}

local notation "𝓜" => planeNet G.net


theorem chart (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) :
    Chart 𝓜 (distance p) (cut p b) 48 b := by
  refine ⟨h.pos,distance_lip _,cut_lip _ _,?_,fun _ => h.near,h.inside,h.outside,
    fun s hs => distance_rim m h.size ⟨hs.1,?_⟩,fun _ _ => cut_rim m hr _⟩
  · rw [initial h.size]
    exact (domain_bounded p).subset (inter_subset_left.trans inter_subset_left)
  linarith only [hs.2,h.room,h.pos]

end Wide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
