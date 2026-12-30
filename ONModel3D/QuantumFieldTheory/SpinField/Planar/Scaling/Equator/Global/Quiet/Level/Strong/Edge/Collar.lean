module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Edge.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every frontier point in the thin annulus falls on exactly the
local circle used for its shoulder. The selected intersection also
has a uniform neighborhood on that circle. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Edge

open Set Real Metric
open scoped ComplexConjugate

variable {c z w : ℂ} {u : Circle} {s e t : ℝ} {N : Set ℂ}

structure Collar (c : ℂ) (u : Circle) (s e : ℝ) (z : ℂ) : Prop where
  x : e*(coord c u z).re ∈ Ioo (13*s) (17*s)
  y : |(coord c u z).im| ≤ 2*s

theorem Inner.collar (h : Inner c u s e z) : Collar c u s e z :=
  ⟨⟨by linarith only [h.x.1,h.x.2],by linarith only [h.x.1,h.x.2]⟩,h.y⟩

theorem Collar.band (h : Collar c u s e z) : z ∈ Edge.band c u s e :=
  ⟨⟨by linarith only [h.x.1,h.x.2],by linarith only [h.x.1,h.x.2]⟩,
    by linarith only [h.x.1,h.x.2,h.y]⟩

theorem Collar.around (h : Collar c u s e z) (he : |e| = 1) :
    ball z s ⊆ Edge.band c u s e := by
  intro w hw
  have hx := (horizontal c u w z).trans_lt (mem_ball.mp hw)
  have hy := (vertical c u w z).trans_lt (mem_ball.mp hw)
  have hx' : |e*(coord c u w).re - e*(coord c u z).re| < s := by
    rwa [← mul_sub,abs_mul,he,one_mul]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hx'
  obtain ⟨h₃,h₄⟩ := abs_lt.mp hy
  obtain ⟨h₅,h₆⟩ := abs_le.mp h.y
  exact ⟨⟨by linarith only [h₁,h.x.1],by linarith only [h₂,h.x.2]⟩,
    abs_le.mpr ⟨by linarith only [h₃,h₅],by linarith only [h₄,h₆]⟩⟩

theorem Sides.locate (h : Sides N c u s) (hz : z ∈ frontier N)
    (hd : |dist z c - 15*s| < s) :
    ∃ e : ℝ, |e| = 1 ∧ Collar c u s e z := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hd
  have hy := h.flat z hz (by linarith only [h.pos,h₂])
  have hv := Complex.norm_le_abs_re_add_abs_im (coord c u z)
  have hw := Complex.abs_re_le_norm (coord c u z)
  rw [norm_coord] at hv hw
  have hb : |(coord c u z).re| ∈ Ioo (13*s) (17*s) :=
    ⟨by linarith only [h₁,hy,hv],by linarith only [h₂,h.pos,hw]⟩
  have hi : |(coord c u z).im| ≤ 2*s := by linarith only [h.pos,hy]
  rcases le_total 0 (coord c u z).re with h'|h'
  · rw [abs_of_nonneg h'] at hb
    exact ⟨1,abs_one,⟨by rw [one_mul]; exact hb,hi⟩⟩
  exact ⟨-1,by norm_num,⟨by rwa [neg_one_mul,← abs_of_nonpos h'],hi⟩⟩

private theorem trace {B A : Set ℂ} (he : N ∩ B = A ∩ B) (hb : ball z s ⊆ B)
    (hs : 0 < s) (hz : z ∈ frontier N) : z ∈ frontier A := by
  have h : z ∈ interior B := interior_maximal hb isOpen_ball (mem_ball_self hs)
  have hc : z ∈ frontier (N ∩ B) := by
    refine ⟨_root_.mem_closure_iff.mpr ?_,fun hi => hz.2 (interior_mono inter_subset_left hi)⟩
    intro V hv hu
    obtain ⟨y,⟨hy,ht⟩,hn⟩ := _root_.mem_closure_iff.mp hz.1 _ (hv.inter isOpen_ball) ⟨hu,mem_ball_self hs⟩
    exact ⟨y,hy,hn,hb ht⟩
  rw [he] at hc
  exact ((frontier_inter_subset A B hc).resolve_right (fun h' => h'.2.2 h)).1

theorem Shoulder.boundary (h : Shoulder N c u s e) (he : |e| = 1)
    (hs : 0 < s) (hz : z ∈ frontier N) (hc : Collar c u s e z) :
    dist z h.center = h.radius := by
  have hp := hs.trans_le h.large
  rcases h.round with h'|h'
  · have hh := trace h' (hc.around he) hs hz
    rw [frontier_ball _ hp.ne'] at hh
    exact hh
  have hh := trace h' (hc.around he) hs hz
  rw [frontier_compl,frontier_closedBall _ hp.ne'] at hh
  exact hh

theorem Shoulder.circle (h : Shoulder N c u s e) (he : |e| = 1)
    (hs : 0 < s) (hc : Inner c u s e z) (hz : dist z h.center = h.radius) :
    Read.Cut.RoundAt N z (100*(1/100000)*(24*s)) := by
  have hl : 100*(1/100000)*(24*s) ≤ s := by linarith only [hs]
  refine ⟨h.center,h.radius,hl.trans h.large,hz,?_⟩
  have hi := (ball_subset_ball hl).trans (hc.collar.around he)
  have ha (A : Set ℂ) (he : N ∩ band c u s e = A ∩ band c u s e) :
      N ∩ ball z (100*(1/100000)*(24*s)) = A ∩ ball z (100*(1/100000)*(24*s)) := by
    rw [← inter_eq_self_of_subset_right hi,← inter_assoc,he,inter_assoc,
      inter_eq_self_of_subset_right hi]
  exact h.round.imp (ha _) (ha _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Edge
