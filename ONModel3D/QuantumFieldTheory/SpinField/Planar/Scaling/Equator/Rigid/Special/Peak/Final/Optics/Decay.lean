module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Move
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform decay for a shifted source on the whole space.
The price depends polynomially on the allowed displacement and
does not depend on the spatial cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_smooth cut_compact PositiveSource)
open Equator.Quiet.Profile (gain gain_pos codim)
open Source.Lattice (Window Units chartDecay chartDecay_pos scalePrice)
open Source.Motion (D D_pos Q Q_nonneg)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Optics

variable {F : Frame} {w : Window} {m t t' s E B C R : ℝ} {c d x y : Point 2}

def cost (E : ℝ) := 2*(1+E)^2 + 8*(E*(exp 1 * E^3))

theorem cost_one (he : 1 ≤ E) : 1 ≤ cost E := by
  have hp := zero_lt_one.trans_le he
  unfold cost
  linarith only [he,sq_nonneg E,show 0 ≤ E*(exp 1*E^3) by positivity]

theorem At.radius (h : At E s t c) (y : Point 2) :
    (1+‖y‖)^2 ≤ cost E * exp (Single.length t s c y) := by
  have he := zero_lt_one.trans_le h.one
  have hy : ‖y‖ ≤ E + ‖y+c‖ := by
    have hk := norm_le_norm_add_norm_sub (-c) y
    rw [norm_neg,norm_sub_rev,sub_neg_eq_add] at hk
    exact hk.trans (add_le_add h.center le_rfl)
  have hm : Source.quadratic (y+c) ≤ (E*(exp 1 * E^3))*exp (Single.length t s c y) := by
    calc
      _ = (s⁻¹ * exp t) * (s * exp (-t) * Source.quadratic (y+c)) := by
        have hs := h.pos
        rw [exp_neg]
        field_simp
      _ ≤ _ := mul_le_mul (mul_le_mul h.lower h.late (exp_pos _).le he.le)
        (by rw [length_value h.pos]; exact le_add_of_nonneg_left (exp_pos _).le)
        (mul_nonneg (mul_nonneg h.pos.le (exp_pos _).le) (Source.quadratic_nonneg _)) (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hy) 2).trans ?_
  unfold cost
  linarith only [sq_nonneg (1+E-‖y+c‖),Source.Lattice.quadratic_lower (y+c),hm,
    mul_le_mul_of_nonneg_left (one_le_exp (h.length_nonneg y)) (sq_nonneg (1+E))]

theorem segment {L M a : ℝ} (hl : a ≤ cost E * exp L) (hm : a ≤ cost E * exp M)
    (he : 1 ≤ E) {r : ℝ} (hr : r ∈ uIcc L M) : a ≤ cost E * exp r := by
  have hp := zero_le_one.trans (cost_one he)
  rcases min_le_iff.mp hr.1 with h|h
  · exact hl.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) hp)
  exact hm.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) hp)

theorem gain_change (hν : IsFreeBoundaryState betaChi F.ν) (hb : scalePrice F.ν B)
    (ha : ∀ r, |codim F.ν r| ≤ C) (he : 1 ≤ E) {L M : ℝ}
    (hl : (1+‖y‖)^2 ≤ cost E * exp L) (hm : (1+‖y‖)^2 ≤ cost E * exp M) :
    |gain F.ν F.t (exp L) - gain F.ν F.t (exp M)| ≤
      C*(B^2*cost E^3)*chartDecay y*|L-M| := by
  have hc := (abs_nonneg _).trans (ha 0)
  have h (r : ℝ) (hr : r ∈ uIcc L M) :
      ‖-codim F.ν (F.t+r)*gain F.ν F.t (exp r)‖ ≤ C*(B^2*cost E^3)*chartDecay y := by
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (gain_pos (exp_pos r)),mul_assoc]
    exact mul_le_mul (ha _) (hb.gain_le (cost_one he) (segment hl hm he hr) F.t)
      (gain_pos (exp_pos r)).le hc
  have hi := (convex_uIcc L M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (Source.Insertion.gain_hasDerivAt_exp hν F.t r).hasDerivWithinAt) h
    right_mem_uIcc left_mem_uIcc
  rwa [Real.norm_eq_abs,Real.norm_eq_abs] at hi

end Optics

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
