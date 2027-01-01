module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Perturb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A perturbation proportional to the local tail obeys the same spatial decay and local regularity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Expansion (affine)

namespace Chart

variable {F : Frame} {G : Primitive.Control} {B D d M C a q p l σ K H L t u v ρ m e β : ℝ}
    {j : Site} {f g ω : Point 2 → ℝ} {x c y z : Point 2}
    {S : Shell F.ν B G} {w : Window}

theorem dilute (ht : t ∈ Icc (0:ℝ) 1) (hg : Test 1 x g) (hL : 1 ≤ L) :
    |t*(tail L c x*g z)| ≤ 243 * tail L c z := by
  by_cases hz : g z = 0
  · rw [hz,mul_zero,mul_zero,abs_zero]
    exact mul_nonneg (by norm_num) (tail_mem hL c z).1.le
  have he := near_support hg hz
  rw [abs_mul,abs_of_nonneg ht.1,abs_mul,abs_of_pos (tail_mem hL c x).1]
  exact (mul_le_of_le_one_left (mul_nonneg (tail_mem hL c x).1.le (abs_nonneg _)) ht.2).trans
    ((mul_le_of_le_one_right (tail_mem hL c x).1.le (hg.bounded _)).trans
      (tail_transfer (by rw [dist_comm]; linarith only [he] : dist z x ≤ 2) _ _))

theorem gradient (ht : t ∈ Icc (0:ℝ) 1) (hg : Test 1 x g) (hL : 1 ≤ L)
    (hd : dist y z ≤ 1) :
    |t*(tail L c x*(g y-g z))| ≤ 243 * tail L c z * dist y z^(1/8:ℝ) := by
  by_cases hz : g y-g z = 0
  · rw [hz,mul_zero,mul_zero,abs_zero]
    have he := (tail_mem hL c z).1
    positivity
  have he : dist z x ≤ 2 := by
    by_cases h : g z = 0
    · have hi := near_support hg (show g y ≠ 0 by intro i; exact hz (by rw [i,h,sub_self]))
      rw [dist_comm]
      exact (dist_triangle x y z).trans (by linarith only [hi,hd])
    have hi := near_support hg h
    rw [dist_comm]; linarith only [hi]
  rw [abs_mul,abs_of_nonneg ht.1,abs_mul,abs_of_pos (tail_mem hL c x).1]
  have hi := hg.smooth y z
  rw [div_one] at hi
  exact (mul_le_of_le_one_left (mul_nonneg (tail_mem hL c x).1.le (abs_nonneg _)) ht.2).trans
    (mul_le_mul (tail_transfer he _ _) hi (abs_nonneg _) (mul_nonneg
      (by norm_num) (tail_mem hL c z).1.le))

def expense (K L : ℝ) := (11*K*plain K+243)*(8*L^2)^3

theorem expense_one (hk : 1 ≤ K) (hL : 1 ≤ L) : 1 ≤ expense K L := by
  have he := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 11)
    (zero_le_one.trans hk)) (plain_pos hk).le
  exact one_le_mul_of_one_le_of_one_le (by linarith only [he])
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL)))

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
