module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Lune.Cost
import Mathlib.Tactic.Linarith

/-! Four small frames at the intersections of the annulus boundary
with the imaginary axis cover both ends of each cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune

open Set Real Metric
open Loop (patch)
open Refined.Table (annulus innerRadius outerRadius)
open Corner.Shape (radius)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Strong.Opening (Frames)

variable {b : ℝ} {z : ℝ × ℝ} {x : ℂ}

abbrev End := Bool × Bool

def angle (z : ℝ × ℝ) (i : Bool) := if i then z.1+z.2 else z.1-z.2

def marker (z : ℝ × ℝ) (i : End) : ℂ :=
  ⟨0, if i.2 then radius (angle z i.1) else -radius (angle z i.1)⟩

def frame (z : ℝ × ℝ) (i : End) := ball (marker z i) (1/1000)

def piece (z : ℝ × ℝ) (b : ℝ) (i : End) := ball (marker z i) (200*b) ∩ annulus z

theorem angle_mem (hz : z ∈ patch) (i : Bool) : angle z i ∈ interval := by
  cases i
  · exact lower_angle hz
  exact upper_angle hz

theorem marker_norm (hz : z ∈ patch) (i : End) :
    ‖marker z i‖ = radius (angle z i.1) := by
  have hp := (radius_bounds (angle_mem hz i.1)).1
  have h : |(marker z i).im| = radius (angle z i.1) := by
    change |if i.2 then radius (angle z i.1) else -radius (angle z i.1)| = _
    split <;> simp [abs_of_nonneg (show 0 ≤ radius (angle z i.1) by linarith only [hp])]
  have hl := Complex.abs_im_le_norm (marker z i)
  have hu := Complex.norm_le_abs_re_add_abs_im (marker z i)
  rw [h,show (marker z i).re = 0 from rfl,abs_zero,zero_add] at hu
  exact le_antisymm hu (h ▸ hl)

theorem margin (hz : z ∈ patch) : 1/4 ≤ outerRadius z - innerRadius z := by
  rw [lower_eq hz,upper_eq hz]
  linarith only [length_ge hz]

theorem markers_apart (hz : z ∈ patch) {i j : End} (h : i ≠ j) :
    1/4 ≤ dist (marker z i) (marker z j) := by
  rw [dist_eq_norm]
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im,le_abs]
  have ha := lower_bound hz
  have hb := margin hz
  unfold outerRadius innerRadius at *
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  cases i <;> cases k <;> cases j <;> cases l <;>
    simp [marker,angle] at h ⊢ <;> first | left; linarith only [ha,hb] | right; linarith only [ha,hb]

theorem piece_open (z : ℝ × ℝ) (b : ℝ) (i : End) : IsOpen (piece z b i) :=
  isOpen_ball.inter (isOpen_ball.sdiff isClosed_closedBall)

theorem frames {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} (m : Seamless (planeNet G.net)) (hz : z ∈ patch) (hb : b ∈ smallWidth) :
    Frames (planeNet G.net) (annulus z \ closure (overlap z)) (annulus z)
      (frame z) (piece z b) where
  opened _ := isOpen_ball
  rim i := Refined.Cell.disk m (marker z i) (by norm_num)
  read := piece_open z b
  within _ _ hx := ⟨ball_subset_ball (by linarith only [hb.2] : 200*b ≤ 1/1000) hx.1,hx.2⟩
  remote i := Set.disjoint_left.mpr fun x hx hy => by
    have hl := far hz ⟨hx.1,fun h => hx.2 (subset_closure h)⟩
    have hu := (Complex.abs_re_le_norm (x-marker z i)).trans_lt
      (show ‖x-marker z i‖ < 1/1000 by rw [← dist_eq_norm]; exact hy)
    rw [Complex.sub_re,show (marker z i).re = 0 from rfl,sub_zero] at hu
    linarith only [hl,hu]
  apart i j h := Set.disjoint_left.mpr fun x hx hy => by
    have hl := (markers_apart hz h).trans (dist_triangle _ x _)
    rw [dist_comm _ x] at hl
    linarith only [hl,mem_ball.mp hx.1,mem_ball.mp hy,hb.2]

theorem ends (hb : b ∈ smallWidth) (hz : z ∈ patch) (hx : x ∈ annulus z)
    (hr : |x.re| ≤ reach b z.2) (hd : depth z x ≤ 8*b) :
    ∃ i, x ∈ piece z b i := by
  have ha := hr.trans (reach_bounds hb hz.2).2
  obtain ⟨hl,hu⟩ := annulus_mem.mp hx
  obtain ⟨i,hi⟩ : ∃ i, |‖x‖-radius (angle z i)| ≤ 8*b := by
    rcases min_le_iff.mp hd with h|h
    · exact ⟨false,(abs_of_pos (sub_pos.mpr hl)).trans_le h⟩
    exact ⟨true,by change |‖x‖-outerRadius z| ≤ 8*b; rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hu)]; exact h⟩
  have ht : abs (|x.im|-radius (angle z i)) ≤ 68*b := by
    obtain ⟨ha',hb'⟩ := abs_le.mp hi
    exact abs_le.mpr ⟨by linarith only [ha',Complex.norm_le_abs_re_add_abs_im x,ha],
      by linarith only [hb',Complex.abs_im_le_norm x,hb.1]⟩
  have hm (k : Bool) (hk : |x.im-(marker z (i,k)).im| ≤ 68*b) : x ∈ piece z b (i,k) := by
    refine ⟨mem_ball.mpr ?_,hx⟩
    rw [dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    rw [Complex.sub_re,Complex.sub_im,show (marker z (i,k)).re = 0 from rfl,sub_zero]
    linarith only [ha,hk,hb.1]
  rcases le_total 0 x.im with h|h
  · rw [abs_of_nonneg h] at ht
    exact ⟨_,hm true ht⟩
  rw [abs_of_nonpos h,← abs_neg,neg_sub,sub_neg_eq_add] at ht
  rw [add_comm,← sub_neg_eq_add] at ht
  exact ⟨_,hm false ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune
end
