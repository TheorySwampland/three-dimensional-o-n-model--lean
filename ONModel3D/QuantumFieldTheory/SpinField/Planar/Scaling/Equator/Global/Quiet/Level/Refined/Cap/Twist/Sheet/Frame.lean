module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sheet.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The same open frame encloses the physical arms and a fixed
fraction of a height around each of them. It also accommodates the
unclipped first generation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sheet

open Real Set Metric
open scoped ComplexConjugate

variable {u w σ L r : ℝ} {z e : ℂ} {p : ℝ × ℂ}

open Fan

variable {k n j N : ℕ} {R c : ℝ}

/-- Angular size for both a parent window and the unclipped first level. -/
def breadth (k : ℕ) : ℝ := 262 + k

def frame (k : ℕ) (u : ℝ) (n j : ℕ) :=
  ball (0:ℂ) (1-u/8) ∩ ball (point (angle k n j)) (breadth k * width k n)

theorem frame_open (k : ℕ) (u : ℝ) (n j : ℕ) : IsOpen (frame k u n j) :=
  isOpen_ball.inter isOpen_ball

theorem transport (hs : |σ| = 1) (hu : 0 < u) (hk : 0 < k)
    (hz : z ∈ frame k u n j) :
    ‖z‖ < 1 ∧ boost σ (width k n) (point (angle k n j)) (inverse σ u z) ∈
      cone (size (breadth k) * width k n) := by
  have hi := mem_ball_zero_iff.mp hz.1
  have ht : Band u (width k n) (breadth k) (point (angle k n j)) z :=
    ⟨hu,positive hk n,unit _,hi.le,(mem_ball.mp hz.2).le⟩
  exact ⟨by linarith only [hi,hu],ht.contains hs⟩

theorem root (hk : 0 < k) : (k:ℝ) * width k 0 = 2*π := by
  simpa only [angle,count,pow_zero,mul_one] using last hk 0

theorem wide (hk : 0 < k) (hr : R ≤ 129) (hz : z ∈ parent (window k R) n j)
    (h₀ : ‖z‖ ≤ 1) :
    dist z (point (angle k n j)) ≤ (breadth k - 1) * width k n := by
  cases n with
  | zero =>
    have ht := dist_triangle z 0 (point (angle k 0 j))
    rw [dist_zero_right,dist_zero_left,unit] at ht
    unfold breadth
    linarith only [ht,h₀,positive hk 0,root hk,pi_gt_three]
  | succ n =>
    exact (shell hk hr n j hz).trans (mul_le_mul_of_nonneg_right
      (by unfold breadth; linarith only [Nat.cast_nonneg (α := ℝ) k]) (positive hk _).le)

theorem reserve (hk : 0 < k) (hc : c ≤ 1/16) (hu : 0 < u) (hl : u ≤ 1/8)
    (hh : Height k N c u) (hn : n ≤ N) (hr : R ≤ 129)
    (hz : z ∈ parent (window k R) n j ∩ ball (0:ℂ) (radius u 2)) :
    closedBall z (u/16) ⊆ frame k u n j := by
  obtain ⟨_,_,hq⟩ := radius_gap hu hl
  have he := mem_ball_zero_iff.mp hz.2
  have h₀ : ‖z‖ ≤ 1 := by linarith only [hu,he,hq]
  have hw := positive hk n
  have hd : u ≤ width k n :=
    (hh.controls hn).2.trans (by
      have hv := mul_le_mul_of_nonneg_right hc hw.le
      have ht := relative_mem N n
      linarith only [hw,mul_le_mul_of_nonneg_right hv ht.1.le,mul_le_mul_of_nonneg_left ht.2 hw.le])
  intro y hy
  have ht := dist_triangle y z 0
  rw [dist_zero_right,dist_zero_right] at ht
  exact ⟨mem_ball_zero_iff.mpr (by linarith only [ht,he,hq,mem_closedBall.mp hy,hu]),
    mem_ball.mpr ((dist_triangle y z _).trans_lt
      (by linarith only [mem_closedBall.mp hy,wide hk hr hz.1 h₀,hd,hw]))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sheet
end
