module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Timelike.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Every intermediate boosted cone stays in the half disk. Work
in null coordinates so both endpoints obey the same estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Timelike

open UniqueCFT.Geometry.Wedge (Point boost)
open UniqueCFT.Geometry.Pulse (plane position time)
open Rigid.Special.Axis.Dilation (core unit)
open Real (exp log)
open Set

variable {a t r : ℝ} {p : Point}

private theorem coordinates (hp : p ∈ core (1/32)) :
    |p.1| < 1/32 ∧ |p.2.1| < 1/32 ∧ |p.2.2| < 1/32 := by
  change ‖position p‖ + |time p| < 1/32 at hp
  have hx := Complex.abs_re_le_norm (position p)
  have hy := Complex.abs_im_le_norm (position p)
  have he : p.1 = (position p).im - time p := by
    simp only [position,time]
    ring
  have hf : p.2.2 = (position p).im + time p := by
    simp only [position,time]
    ring
  refine ⟨?_,hx.trans_lt ((le_add_of_nonneg_right (abs_nonneg _)).trans_lt hp),?_⟩
  · rw [he]
    exact (abs_sub _ _).trans_lt ((add_le_add hy le_rfl).trans_lt hp)
  rw [hf]
  exact (abs_add_le _ _).trans_lt ((add_le_add hy le_rfl).trans_lt hp)

theorem boosted (ha : a ∈ window) :
    boost (exp (a-log 2)) '' core (1/32) ⊆ core (1/2) := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨h₁,h₂,h₃⟩ := coordinates hp
  obtain ⟨hl,hu⟩ := range ha
  let q := boost (exp (a-log 2)) p
  have hq : |q.1| < 6/32 := by
    change |p.1 / exp (a-log 2)| < 6/32
    rw [abs_div,abs_of_pos (Real.exp_pos _),div_lt_iff₀ (Real.exp_pos _)]
    linarith only [h₁,hl]
  have hr : |q.2.2| < 6/32 := by
    change |exp (a-log 2) * p.2.2| < 6/32
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_lt_mul_of_pos_left h₃ (Real.exp_pos _)).trans (by linarith only [hu])
  have hs : |(position q).im| < 6/32 := by
    change |(q.1+q.2.2)/2| < 6/32
    rw [abs_div,abs_of_pos (two_pos : (0:ℝ)<2)]
    linarith only [abs_add_le q.1 q.2.2,hq,hr]
  have ht : |time q| < 6/32 := by
    rw [time,abs_div,abs_of_pos (two_pos : (0:ℝ)<2)]
    linarith only [abs_sub q.2.2 q.1,hq,hr]
  change ‖position q‖ + |time q| < 1/2
  have hx : |(position q).re| < 1/32 := h₂
  linarith only [Complex.norm_le_abs_re_add_abs_im (position q),hx,hs,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Timelike
end
