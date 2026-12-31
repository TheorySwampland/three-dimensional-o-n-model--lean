module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Pivot.Side
public import Mathlib.Tactic.Positivity

/-! Where the circular cuts meet the patch, both supporting heights are small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar

open Set Metric Biarc Pivot
open Pivot.Join (patch Data)
open scoped RealInnerProductSpace

variable {f k : Frame} {a b h L r : ℝ} {y : Space} {z : ℂ} {e : Bool} {p : Patch} {s : Support}

def depth (h : ℝ) := h^2/10^14

def drift (h d : ℝ) := 10*d^2+h/10^8*d

theorem depth_small (g : Data f k a b h L) : |depth h| ≤ 1 := by
  unfold depth
  rw [abs_of_nonneg (by positivity)]
  linarith only [pow_le_pow_left₀ g.pos.le g.tiny 2]

theorem drift_pos (hh : 0 < h) (hd : 0 ≤ r) : 0 ≤ drift h r := by
  unfold drift
  positivity

theorem drift_estimate (g : Data f k a b h L) (ht : ‖k.normal-f.normal‖ ≤ h/10^8)
    (hy : ‖y‖ = 1) :
    |k.score a y-f.score b y| ≤ drift h ‖y-f.base‖ := by
  have hh := abs_real_inner_le_norm (k.normal-f.normal) (y-f.base)
  have hi : ⟪k.normal,f.base⟫ = 0 := by rw [← g.same,k.nb]
  rw [inner_sub_left,inner_sub_right,inner_sub_right,f.nb,hi,sub_zero,sub_zero] at hh
  have hj := abs_le.mp (hh.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _)))
  have hd := sq_nonneg ‖y-f.base‖
  rw [f.score_chord b hy,k.score_chord a hy,g.same,drift]
  apply abs_le.mpr
  constructor <;> linarith only [hj.1,hj.2,
    mul_le_mul_of_nonneg_right (abs_le.mp g.roof.2).1 hd,
    mul_le_mul_of_nonneg_right (abs_le.mp g.roof.2).2 hd,
    mul_le_mul_of_nonneg_right (abs_le.mp g.floor.2).1 hd,
    mul_le_mul_of_nonneg_right (abs_le.mp g.floor.2).2 hd]

theorem side_estimate (g : Data f k a b h L) (ht : ‖k.normal-f.normal‖ ≤ h/10^8)
    (hy : ‖y‖ = 1) (hs : y ∈ side e (patch f k a b L)) :
    -drift h ‖y-f.base‖ < sign e (f.score b y) := by
  have hp := drift_pos g.pos (norm_nonneg (y-f.base))
  cases e
  · have hi : f.score b y < 0 := (Support.mem_reverse _).mp hs.1
    exact lt_of_le_of_lt (neg_nonpos.mpr hp) (neg_pos.mpr hi)
  rcases hs with hz|hz
  · exact lt_of_le_of_lt (neg_nonpos.mpr hp) hz
  change -_ < f.score b y
  linarith only [show 0 < k.score a y from hz.1,(abs_le.mp (drift_estimate g ht hy)).2]

theorem free_estimate (g : Data f k a b h L) (ht : ‖k.normal-f.normal‖ ≤ h/10^8)
    (hy : ‖y‖ = 1) (hs : y ∈ free e (patch f k a b L) (clip e f b r)) :
    sign e (f.score b y) < max (drift h ‖y-f.base‖) r := by
  rcases hs with hs|hs
  · have hi := side_estimate g ht hy hs
    rw [sign_not,neg_lt_neg_iff] at hi
    exact hi.trans_le (le_max_left _ _)
  exact ((half_free hy).mp hs).trans_le
    ((sub_le_self _ (by positivity)).trans (le_max_right _ _))

theorem crossing (g : Data f k a b h L) (ht : ‖k.normal-f.normal‖ ≤ h/10^8)
    (hy : ‖y‖ = 1) (hs : y ∈ slit (patch f k a b L) f b r) :
    -drift h ‖y-f.base‖ < r-15*‖y-f.base‖^2 := by
  rcases hs with ⟨h₁|h₁,h₂|h₂⟩
  · exact False.elim (disjoint_left.mp (sides true _) h₂ h₁)
  · exact (side_estimate g ht hy h₁).trans ((half_free hy).mp h₂)
  · exact (side_estimate g ht hy h₂).trans ((half_free hy).mp h₁)
  have hi : f.score b y < r-15*‖y-f.base‖^2 := (half_free hy).mp h₁
  have hj : -f.score b y < r-15*‖y-f.base‖^2 := (half_free hy).mp h₂
  linarith only [hi,hj,drift_pos g.pos (norm_nonneg (y-f.base))]

theorem narrow (hh : 0 < h) (hd : 0 ≤ r) (hc : -drift h r < depth h-15*r^2) :
    r < h/100 ∧ drift h r < h^2/4 := by
  unfold drift depth at *
  have hi : r < h/100 := by
    by_contra! hn
    linarith only [mul_le_mul_of_nonneg_right hn hd,mul_le_mul_of_nonneg_left hn hh.le,
      hc,sq_pos_of_pos hh]
  exact ⟨hi,by linarith only [pow_le_pow_left₀ hd hi.le 2,
    mul_le_mul_of_nonneg_left hi.le hh.le,sq_pos_of_pos hh]⟩

theorem pocket (g : Data f k a b h L) (ht : ‖k.normal-f.normal‖ ≤ h/10^8)
    (hy : ‖y‖ = 1) (hs : y ∈ slit (patch f k a b L) f b (depth h)) :
    ‖y-f.base‖ < h ∧ |f.score b y| < h^2 ∧ |k.score a y| < h^2 := by
  obtain ⟨hd,hm⟩ := narrow g.pos (norm_nonneg _) (crossing g ht hy hs)
  have hp := sq_pos_of_pos g.pos
  have hi := max_lt hm (show depth h < h^2/4 by unfold depth; linarith only [hp])
  have hj : f.score b y < h^2/4 := (free_estimate g ht hy hs.1).trans hi
  have hk : -f.score b y < h^2/4 := (free_estimate g ht hy hs.2).trans hi
  have hn := abs_lt.mp ((drift_estimate g ht hy).trans_lt hm)
  refine ⟨by linarith only [hd,g.pos],abs_lt.mpr ?_,abs_lt.mpr ?_⟩ <;>
    constructor <;> linarith only [hp,hj,hk,hn.1,hn.2]

def screen (p : Patch) (f k : Frame) (a b h : ℝ) :=
  slit p f b (depth h) ∩ (ball f.base h ∩ ({y | |f.score b y| < h^2} ∩ {y | |k.score a y| < h^2}))

theorem screen_open : IsOpen (screen p f k a b h) := by
  have hi (j : Frame) (c : ℝ) : IsOpen {y | |j.score c y| < h^2} :=
    isOpen_lt (continuous_const.sub (continuous_const.inner continuous_id)).abs continuous_const
  exact (slit_open _ _ _ _).inter (isOpen_ball.inter ((hi f b).inter (hi k a)))

theorem observation : Join.View f k a b h (screen p f k a b h) := by
  refine ⟨?_,fun _ hz => le_of_lt hz.2.2.1,fun _ hz => le_of_lt hz.2.2.2⟩
  intro y hy
  rw [← dist_eq_norm]
  exact (mem_ball.mp hy.2.1).le

theorem test_eq (g : Data f k a b h L) (ht : ‖k.normal-f.normal‖ ≤ h/10^8) :
    stereo ⁻¹' screen (patch f k a b L) f k a b h =
      stereo ⁻¹' slit (patch f k a b L) f b (depth h) := by
  refine Subset.antisymm (fun _ hy => hy.1) ?_
  intro z hz
  obtain ⟨hd,hi⟩ := pocket g ht (stereo_unit z) hz
  exact ⟨hz,mem_ball.mpr (by rwa [dist_eq_norm]),hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar
end
