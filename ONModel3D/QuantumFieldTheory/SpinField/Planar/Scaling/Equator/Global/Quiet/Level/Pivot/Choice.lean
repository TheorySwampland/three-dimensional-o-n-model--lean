module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Along
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose a pivot on the required arm, inside a short interval of
possible chords. Both supporting circles remain genuine circles in
its chart, and its displacement from the linear model is controlled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set Real Biarc
open scoped RealInnerProductSpace

def backward (f : Frame) : Frame := { f with hand := -f.hand, hh := by rw [neg_sq,f.hh] }

theorem backward_tangent (f : Frame) : (backward f).tangent = -f.tangent := by
  change (-f.hand) • skew f.normal f.base = -(f.hand • skew f.normal f.base)
  rw [neg_smul]

def center (f : Frame) (x : ℝ) := f.base + x • f.tangent

theorem center_dist (f : Frame) (x y : ℝ) : ‖center f x-center f y‖ = |x-y| := by
  rw [center,center,add_sub_add_left_eq_sub,← sub_smul,norm_smul,
    Real.norm_eq_abs,f.norm_tangent,mul_one]

theorem center_base (f : Frame) (x : ℝ) : ‖center f x-f.base‖ = |x| := by
  rw [center,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,f.norm_tangent,mul_one]

theorem center_tangent (f : Frame) (x : ℝ) : ⟪f.tangent,center f x⟫ = x := by
  rw [center,inner_add_right,real_inner_smul_right,f.tb,f.tt,zero_add,mul_one]

variable {f k : Frame} {a b x y L e : ℝ}

structure Choice (f k : Frame) (a b y L e : ℝ) : Prop where
  length : L ∈ Ioc (0:ℝ) (1/10^80)
  sign : |e| = 1
  same : Support.based k a = Support.based f a
  radial : (Support.based f b).radial k ≠ 0
  near : ‖k.base-center f y‖ ≤ L/400
  base : ‖k.base-f.base‖ ≤ 10^9*L
  normal : ‖k.normal-f.normal‖ ≤ 10^11*L
  tangent : ‖k.tangent-e • f.tangent‖ ≤ 10^11*L
  height : |⟪f.normal,k.base⟫| ≤ 10^20*L^2

theorem choose_forward (ha : |a| ≤ 11) (hab : a ≠ b)
    (hy : |y| ≤ 2*10^8*L) (hL : L ∈ Ioc (0:ℝ) (1/10^80)) (f : Frame) :
    ∃ k, Choice f k a b y L 1 := by
  obtain ⟨x,hx,hh⟩ := choose_chord hab y (div_pos hL.1 (by norm_num : (0:ℝ) < 500))
  have hi : |x| ≤ 10^9*L := by
    have hu : |x| ≤ |x-y|+|y| := by simpa only [sub_add_cancel] using abs_add_le (x-y) y
    linarith only [hu,hy,hx,hL.1]
  have g : Along a x := ⟨ha,by linarith only [hi,hL.2]⟩
  have hp : x^2 ≤ 10^18*L^2 := by
    have hk := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at hk
    linarith only [hk]
  refine ⟨g.frame f,hL,abs_one,g.same f,?_,?_,(g.dist f).trans_le hi,?_,?_,?_⟩
  · rw [other_radial]
    exact hh
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (center f x) _).trans ?_
    rw [center_dist]
    have hl : ‖(g.frame f).base - center f x‖ ≤ 7*x^2 := g.linear f
    linarith only [hl,hx,hp,mul_le_mul_of_nonneg_right hL.2 hL.1.le,hL.1]
  · linarith only [g.normal f,hi,hL.1]
  · rw [one_smul]
    linarith only [g.tangent f,hi,hL.1]
  change |⟪f.normal,f.anchor a x 1⟫| ≤ _
  rw [f.anchor_normal,abs_div,abs_mul,abs_of_nonneg (sq_nonneg x),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg x),hp,sq_nonneg L]

theorem choose_backward (ha : |a| ≤ 11) (hab : a ≠ b)
    (hy : |y| ≤ 2*10^8*L) (hL : L ∈ Ioc (0:ℝ) (1/10^80)) (f : Frame) :
    ∃ k, Choice f k a b y L (-1) := by
  obtain ⟨k,hk⟩ := choose_forward ha hab hy hL f
  refine ⟨backward k,hL,by norm_num,hk.same,hk.radial,hk.near,hk.base,hk.normal,?_,hk.height⟩
  rw [backward_tangent,neg_smul,show -k.tangent - -((1:ℝ) • f.tangent) = -(k.tangent - (1:ℝ) • f.tangent) by abel,norm_neg]
  exact hk.tangent

namespace Choice

variable (h : Choice f k a b y L e)
include h

theorem coordinate : |⟪f.tangent,k.base⟫-y| ≤ L/400 := by
  have hi := abs_real_inner_le_norm f.tangent (k.base-center f y)
  rw [inner_sub_right,center_tangent,f.norm_tangent,one_mul] at hi
  exact hi.trans h.near

theorem project (u : Space) :
    |⟪k.tangent,u⟫-e*(⟪f.tangent,u⟫-y)| ≤
      10^11*L*‖u-k.base‖ + L/400 := by
  have hh := abs_real_inner_le_norm (k.tangent-e • f.tangent) (u-k.base)
  rw [inner_sub_left,inner_sub_right,k.tb,sub_zero,real_inner_smul_left,inner_sub_right] at hh
  have hi : |e*(y-⟪f.tangent,k.base⟫)| ≤ L/400 := by
    rw [abs_mul,h.sign,one_mul,abs_sub_comm]
    exact h.coordinate
  refine le_trans ?_ (add_le_add (hh.trans
    (mul_le_mul_of_nonneg_right h.tangent (norm_nonneg _))) hi)
  refine le_trans ?_ (abs_add_le _ _)
  apply le_of_eq
  congr 1
  ring

end Choice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
