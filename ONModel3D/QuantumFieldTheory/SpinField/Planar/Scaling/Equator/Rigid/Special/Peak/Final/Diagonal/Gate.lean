module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Elapsed.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both scalar gates are exactly one when the conformal
denominator and its reciprocal are below their working cutoffs. -/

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

open Source.Cap (gate gate_zero window window_range opposite_origin)
open Equator.Quiet.Sphere (chord)

def mask (n t s : ℝ) (y : Point 2) :=
  Elapsed.mask n s (-(exp (-t)) • y)

theorem range (n t s : ℝ) (y : Point 2) : mask n t s y ∈ Icc (0:ℝ) 1 :=
  window_range ..

theorem gate_one (hn : 8 ≤ n) (hr : (1+exp (n/2))⁻¹ ≤ r) : gate n r = 1 := by
  have hp := lt_of_lt_of_le (by positivity : 0 < (1+exp (n/2))⁻¹) hr
  have hl : 1+exp (n/2) ≤ exp (n-1) := by
    have hm : 1 ≤ exp (n/2) := one_le_exp (by linarith only [hn])
    have he : 2 ≤ exp (n/2-1) := by linarith only [hn,add_one_le_exp (n/2-1)]
    rw [show n-1 = (n/2-1)+n/2 by ring,exp_add]
    exact (show 1+exp (n/2) ≤ 2*exp (n/2) by linarith only [hm]).trans
      (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  have he : exp (1-n) ≤ r := by
    rw [show 1-n = -(n-1) by ring,exp_neg]
    exact ((inv_le_inv₀ (exp_pos _) (by positivity)).mpr hl).trans hr
  rw [gate,ite_eq_left hp,smoothTransition.one_of_one_le]
  linarith only [(le_log_iff_exp_le hp).mpr he]

theorem middle (hn : 8 ≤ n) (hs : 0 < s)
    (hl : exp (-(n/2)) ≤ Q s x) (hu : Q s x ≤ exp (n/2)) :
    Elapsed.mask n s x = 1 := by
  have hq := (exp_pos _).trans_le hl
  have he := opposite_origin (atPoint s x)
  rw [quadratic_atPoint hs.le] at he
  have hi : (Q s x)⁻¹ ≤ exp (n/2) := by
    rw [inv_le_comm₀ hq (exp_pos _),← exp_neg]
    exact hl
  have h₀ : chord 0 (atPoint s x)/4 = (1+(Q s x)⁻¹)⁻¹ := by
    have hh : (1+(Q s x)⁻¹)⁻¹ + (1+Q s x)⁻¹ = 1 := by field_simp; ring
    linarith only [hh,he]
  unfold Elapsed.mask window
  have hlo : (1+exp (n/2))⁻¹ ≤ chord 0 (atPoint s x)/4 := by
    rw [h₀]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (add_le_add le_rfl hi)
  have hhi : (1+exp (n/2))⁻¹ ≤ 1-chord 0 (atPoint s x)/4 := by
    rw [he]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (add_le_add le_rfl hu)
  rw [gate_one hn hlo,gate_one hn hhi,one_mul]

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
