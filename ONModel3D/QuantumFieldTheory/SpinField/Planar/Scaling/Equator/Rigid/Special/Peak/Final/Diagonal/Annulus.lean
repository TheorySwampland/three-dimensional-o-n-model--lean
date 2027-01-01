module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Gate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Relate the spherical annular cutoff to the physical
leg in the original frame. The transition radii need only
be compared to fixed powers of the outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r v ε H A E J K h : ℝ}

structure Range (n v t s : ℝ) : Prop where
  wide : 80 ≤ n
  rate : v ≤ n/8
  time : t ∈ Icc (0:ℝ) 1
  band : s ∈ Peak.Exchange.band v

namespace Range

variable (a : Range n v t s)
include a

theorem positive : 0 < s := (exp_pos _).trans_le a.band.1

theorem active (hl : exp (-(n/8)) ≤ ‖y‖) (hu : ‖y‖ ≤ exp (n/8)) :
    mask n t s y = 1 := by
  let x := -(exp (-t)) • y
  have hx : ‖x‖ = exp (-t)*‖y‖ := by
    rw [show x = -(exp (-t)) • y from rfl,norm_smul,norm_neg,Real.norm_of_nonneg (exp_pos _).le]
  refine middle (x := x) (by linarith only [a.wide]) a.positive ?_ ?_
  · have hd : exp (-(n/8))*‖x‖^2 ≤ s*(4*Source.quadratic x) :=
      mul_le_mul ((exp_le_exp.mpr (neg_le_neg a.rate)).trans a.band.1)
        (Source.Lattice.quadratic_lower x) (sq_nonneg _) a.positive.le
    have he := pow_le_pow_left₀ (mul_nonneg (exp_pos (-t)).le (exp_pos (-(n/8))).le)
      (mul_le_mul_of_nonneg_left hl (exp_pos (-t)).le) 2
    rw [← hx] at he
    have hm := (mul_le_mul_of_nonneg_left he (exp_pos (-(n/8))).le).trans hd
    rw [← exp_add,← exp_natCast_mul,← exp_add] at hm
    have h₄ : 4 ≤ exp (3:ℝ) := by linarith only [add_one_le_exp (3:ℝ)]
    have hi := mul_le_mul_of_nonneg_right h₄ (exp_pos (-(n/2))).le
    rw [← exp_add] at hi
    push_cast at hm
    have hj := exp_le_exp.mpr (show 3 + -(n/2) ≤ -(n/8)+2*(-t + -(n/8)) by
      linarith only [a.wide,a.time.2])
    unfold Q
    linarith only [hi,hj,hm]
  · have he : ‖x‖ ≤ exp (n/8) := by
      rw [hx]
      exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
        (neg_nonpos.mpr a.time.1))).trans hu
    have hk := (quadratic_norm x).trans (pow_le_pow_left₀ (norm_nonneg _) he 2)
    refine (mul_le_mul a.band.2 hk (Source.quadratic_nonneg x) (exp_pos _).le).trans ?_
    rw [← exp_natCast_mul,← exp_add,exp_le_exp]
    push_cast
    linarith only [a.rate,a.wide]

theorem compact (h : mask n t s y ≠ 0) : ‖y‖ ≤ exp (2*n) := by
  have h₁ : 1 ≤ n := by linarith only [a.wide]
  let p : Band.Chart :=
    ⟨t,s,n,0,a.time,Peak.Exchange.band_mono (by linarith only [a.rate,a.wide]) a.band,
      h₁,⟨le_rfl,zero_le_one⟩⟩
  have hx : ‖-(exp (-t)) • y‖ ≤ 2*exp n := p.compact h
  rw [norm_smul,norm_neg,Real.norm_of_nonneg (exp_pos _).le,exp_neg,
    inv_mul_le_iff₀ (exp_pos _),mul_left_comm] at hx
  have hh : 2 ≤ exp (1:ℝ) := by linarith only [add_one_le_exp (1:ℝ)]
  refine hx.trans ((mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ exp t * exp n)).trans ?_)
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [a.wide,a.time.2]

end Range

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
