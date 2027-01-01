module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first differences in position and in source parameters
share one bound. The parameter difference retains its decay at
infinity. -/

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

theorem comparison (hb : Constants F.ν B) (he : 1 ≤ E) (hw : 1 ≤ w.f)
    {p q : Point 2} {L M : ℝ}
    (hl : (1+‖y‖)^2 ≤ cost E * exp L) (hm : (1+‖y‖)^2 ≤ cost E * exp M)
    (hp : ‖p-q‖ ≤ R) (hd : |L-M| ≤ 2*E*R) :
    |cut w.f p * gain F.ν F.t (exp L) - cut w.f q * gain F.ν F.t (exp M)| ≤
      variation B E * chartDecay y * R := by
  have h₁ := zero_lt_one.trans_le hb.price.1
  have h₂ := zero_lt_one.trans_le (cost_one he)
  have h₃ := chartDecay_pos y
  have h₄ := (norm_nonneg _).trans hp
  have hcut : |cut w.f p - cut w.f q| ≤ B*R :=
    (hb.edges _ (zero_lt_one.trans_le hw) _ _).trans
      (mul_le_mul (div_le_self h₁.le hw) hp (norm_nonneg _) h₁.le)
  have hleft := (gain_change hb.free hb.price hb.slope he hl hm (F := F)).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  have hright := mul_le_mul hcut (hb.price.gain_le (cost_one he) hm F.t)
    (gain_pos (exp_pos M)).le (mul_nonneg h₁.le h₄)
  have hc : |cut w.f p| ≤ 1 := by
    rw [abs_of_nonneg (cut_mem _ _).1]
    exact (cut_mem _ _).2
  let f (r : ℝ) := gain F.ν F.t (exp r)
  change |cut w.f p * f L - cut w.f q * f M| ≤ _
  rw [show cut w.f p*f L-cut w.f q*f M =
    cut w.f p*(f L-f M)+(cut w.f p-cut w.f q)*f M by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (show 0 < f M from gain_pos (exp_pos _))]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hc).trans hleft)
    hright).trans_eq (by unfold variation amplitude chartDecay; ring)

theorem At.price_change (h : At E s t c) (h' : At E s t' d) (hb : Constants F.ν B)
    (hw : 1 ≤ w.f) (y : Point 2) :
    |Single.field F w t s c y - Single.field F w t' s d y| ≤
      variation B E * chartDecay y * (|t-t'|+‖c-d‖) :=
  comparison hb h.one hw (h.radius y) (h'.radius y)
    (by rw [add_sub_add_left_eq_sub]; exact le_add_of_nonneg_left (abs_nonneg _))
    (h.length_change t' d y)

theorem At.spatial (h : At E s t c) (hb : Constants F.ν B) (hw : 1 ≤ w.f)
    (d x y : Point 2) :
    |source F w t s c d x - source F w t s c d y| ≤
      variation B E * ‖x-y‖ := by
  have hi (x : Point 2) : (1+‖(0:Point 2)‖)^2 ≤ cost E * exp (Single.length t s c x) := by
    simpa using one_le_mul_of_one_le_of_one_le (cost_one h.one) (one_le_exp (h.length_nonneg x))
  have hm : ‖x+d-(y+d)‖ ≤ ‖x-y‖ := by rw [add_sub_add_right_eq_sub]
  have hh := comparison hb h.one hw (hi x) (hi y) hm (h.length_spatial x y)
  simp only [chartDecay,norm_zero,add_zero,Real.one_rpow,mul_one] at hh
  exact hh

end Optics

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
