module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Grade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Positive and negative parts do not increase the local Hölder cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient point_bounded)
open Response (Family Smooth)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v : ℝ} {z : Site}
    {Ω f g : Point 2 → ℝ} {J : Site → ℝ} {i : Fin 3}

open Source.Expansion (affine)
open Moment.Endpoint (Mode Active)

variable {b d : State w} {t p K A C : ℝ}

open Interpolate (Controlled)
open Source.Expansion (Series)

variable {n : ℕ} {x y c : Point 2} {L H : ℝ}


def plus (d : State w) : State w :=
  (⟨fun y => max (d.1 y) 0,d.1.continuous.max continuous_const⟩,
    ⟨fun y => max (d.2 y) 0,d.2.continuous.max continuous_const⟩)

theorem split_dir (d : State w) : plus d - plus (-d) = d := by
  have he (a : ℝ) : max a 0 - max (-a) 0 = a := by
    rcases le_total 0 a with ha|ha
    · rw [max_eq_left ha,max_eq_right (neg_nonpos.mpr ha),sub_zero]
    rw [max_eq_right ha,max_eq_left (neg_nonneg.mpr ha),zero_sub,neg_neg]
  apply Prod.ext
  · exact ContinuousMap.ext fun y => he (d.1 y)
  · exact ContinuousMap.ext fun y => he (d.2 y)

theorem input_plus (d : State w) (y : Point 2) :
    input w (plus d) y = max (input w d y) 0 := by
  change cut w.f y * max (d.1 (pin w y)) 0 = _
  rw [mul_max_of_nonneg _ _ (cut_mem _ _).1,mul_zero]
  rfl

theorem input_pos (d : State w) : 0 ≤ input w (plus d) := by
  intro y
  rw [input_plus]
  exact le_max_right ..

theorem plus_abs (a : ℝ) : |max a 0| ≤ |a| := by
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

theorem Grade.plus_le (h : Grade w c d K) : Grade w c (plus d) K := by
  refine ⟨h.positive,fun y => ?_,fun y z hz => ?_,fun y => ?_⟩
  · rw [input_plus]
    exact (plus_abs _).trans (h.bound y)
  · rw [input_plus,input_plus]
    exact (abs_max_sub_max_le_abs _ _ _).trans (h.local_bound y z hz)
  exact (plus_abs (d.2 y)).trans (h.counter y)

theorem Grade.neg (h : Grade w c d K) : Grade w c (-d) K := by
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using h.smul (-1)

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
