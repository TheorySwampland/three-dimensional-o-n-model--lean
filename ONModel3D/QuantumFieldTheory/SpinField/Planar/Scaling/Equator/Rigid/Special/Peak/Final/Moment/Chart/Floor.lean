module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform positive lower bound on the driven ball in unit coordinates. -/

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

open Equator.Quiet.Profile (amp amp_pos)
open Equator.Quiet.Profile.Insertion (cut_one)
open Source.Lattice (scalePrice)
variable {ν : Construction.Mesh.Grid.Law}

def floor (K : ℝ) := ((exp 1*37)^3)⁻¹ * (K*exp 1)⁻¹

theorem floor_pos (hk : 1 ≤ K) : 0 < floor K := by
  have hh := zero_lt_one.trans_le hk
  unfold floor
  positivity

theorem gain_floor (h : scalePrice ν K) (t : ℝ) (hy : u ∈ Icc (-1:ℝ) (1+log 37)) :
    floor K ≤ gain ν t (exp u) := by
  have he : exp u ≤ exp 1 * 37 := (exp_le_exp.mpr hy.2).trans_eq
    (by rw [exp_add,exp_log (by norm_num : (0:ℝ) < 37)])
  have hk := zero_lt_one.trans_le h.1
  have ht : 1 ≤ exp 1 := one_le_exp zero_le_one
  have ha : (K*exp 1)⁻¹ ≤ amp ν t / amp ν (t+u) := by
    rcases le_total 0 u with hu|hu
    · exact (inv_anti₀ hk (le_mul_of_one_le_right hk.le ht)).trans (h.2 t u hu).1
    have hl := (h.2 (t+u) (-u) (neg_nonneg.mpr hu)).2
    rw [add_neg_cancel_right] at hl
    have hr := hl.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (show 3/4*(-u) ≤ 1 by linarith only [hy.1])) hk.le)
    have hi := inv_anti₀ (div_pos (amp_pos ..) (amp_pos ..)) hr
    rwa [inv_div] at hi
  rw [gain,log_exp]
  exact mul_le_mul (inv_anti₀ (pow_pos (exp_pos u) 3)
    (pow_le_pow_left₀ (exp_pos u).le he 3)) ha (by positivity) (by positivity)

theorem field_floor (h : scalePrice F.ν K) (s : Shape 1 1 L c ω)
    (hl : 1 ≤ L) (hw : 1 ≤ w.f) (hy : ‖y‖ ≤ w.f) (hc : ‖y-c‖ ≤ 6*L) :
    floor K ≤ F.source (cut w.f) ω y := by
  have hp := zero_lt_one.trans_le hl
  have hs := s.local_height one_pos y
  rw [lengths,log_one,neg_zero,zero_add] at hs
  have hu : contour L (y-c) ≤ 37 := by
    have hh := Source.Motion.quadratic_norm (y-c)
    unfold Source.quadratic at hh
    rw [contour,div_mul_eq_div_div,add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    linarith only [hh,pow_le_pow_left₀ (norm_nonneg _) hc 2]
  have he := log_le_log (zero_lt_one.trans_le (contour_one ..)) hu
  have hi := log_nonneg (contour_one L (y-c))
  rw [Frame.source,cut_one (zero_lt_one.trans_le hw) hy,one_mul]
  exact gain_floor h _ ⟨by linarith only [hi,(abs_le.mp hs).1],
    by linarith only [he,(abs_le.mp hs).2]⟩

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
