module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Constants
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Use one envelope for the uniform and spatially decaying estimates of the source along a unit interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile (gain gain_pos codim)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_smooth cut_compact PositiveSource)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open QFTInfra.Foundation (Point)

namespace Chart

variable {F : Frame} {w : Window} {B C K L ρ m u r : ℝ}
    {g ω : Point 2 → ℝ} {c x y z : Point 2}

def tail (L : ℝ) (c y : Point 2) := min 1 ((8*L^2)^3*decay (y-c))

def amplitude (K ρ : ℝ) := K^2 * (exp 11)^3 * ρ^(9/4:ℝ)

theorem tail_mem (h : 1 ≤ L) (c y : Point 2) : tail L c y ∈ Ioc (0:ℝ) 1 := by
  have hl := zero_lt_one.trans_le h
  have hd := decay_pos (y-c)
  exact ⟨lt_min one_pos (by positivity),min_le_left ..⟩

theorem amplitude_pos (h : 1 ≤ K) (hr : 0 < ρ) : 0 < amplitude K ρ := by
  have := zero_lt_one.trans_le h
  unfold amplitude
  positivity

theorem lengths (ω : Point 2 → ℝ) : Unit.lengths 1 ω = ω := by
  funext y
  simp only [Unit.lengths,one_smul,log_one,sub_zero]

variable (h : Optics.Constants F.ν K) (s : Shape 1 ρ L c ω) (d : Range 1 ρ L c x m)
include h s d


theorem segment (hd : dist y z ≤ 1) (hu : u ∈ uIcc (ω y) (ω z)) :
    gain F.ν F.t (exp u) ≤ amplitude K ρ * tail L c z := by
  have he := s.span d hd (y := u) (by rwa [lengths])
  have hh : -log ρ + 2*log (depth 0) ≤ log (exp 11) + u := by
    rw [depth,norm_zero,add_zero,log_one,log_exp]
    have hy := (s.length_bound d y).1
    have hz := (s.length_bound d z).1
    rw [lengths] at hy hz
    rcases min_le_iff.mp hu.1 with h|h <;> linarith only [h,hy,hz]
  have ha := gain_upper h.price (one_le_exp (by norm_num : (0:ℝ) ≤ 11)) d.unit hh F.t
  have hb := gain_upper h.price (one_le_mul_of_one_le_of_one_le
    (one_le_exp (by norm_num : (0:ℝ) ≤ 10)) (allowance_one d.size)) d.unit he F.t
  rw [tail,mul_min_of_nonneg _ _ (amplitude_pos h.price.1 d.unit.1).le,mul_one]
  refine le_min ?_ (hb.trans_eq ?_)
  · simpa only [amplitude,decay,depth,norm_zero,add_zero,one_rpow,mul_one] using ha
  unfold amplitude allowance
  rw [← mul_assoc (exp 10),← exp_add,show (10:ℝ)+1=11 by norm_num]
  ring

theorem below (y : Point 2) :
    |gain F.ν F.t (exp (ω y))| ≤ amplitude K ρ * tail L c y := by
  rw [abs_of_pos (gain_pos (exp_pos _))]
  exact segment h s d (y := y) (by simp) right_mem_uIcc

theorem variation (hd : dist y z ≤ 1) :
    |gain F.ν F.t (exp (ω y))-gain F.ν F.t (exp (ω z))| ≤
      (10*K*(amplitude K ρ * tail L c z)) * dist y z^(1/8:ℝ) := by
  have hv (u : ℝ) (hu : u ∈ uIcc (ω y) (ω z)) :
      ‖-codim F.ν (F.t+u) * gain F.ν F.t (exp u)‖ ≤ K*(amplitude K ρ * tail L c z) := by
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (gain_pos (exp_pos _))]
    exact mul_le_mul (h.slope _) (segment h s d hd hu) (gain_pos (exp_pos _)).le
      (zero_le_one.trans h.price.1)
  have ht := (convex_uIcc (ω y) (ω z)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (Source.Insertion.gain_hasDerivAt_exp h.free F.t u).hasDerivWithinAt)
    hv right_mem_uIcc left_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at ht
  have hn := zero_lt_one.trans_le h.price.1
  have hr := amplitude_pos h.price.1 d.unit.1
  have hp := (tail_mem d.size c z).1
  have hs := s.smooth _ _ hd
  rw [div_one] at hs
  exact ht.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring))

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
