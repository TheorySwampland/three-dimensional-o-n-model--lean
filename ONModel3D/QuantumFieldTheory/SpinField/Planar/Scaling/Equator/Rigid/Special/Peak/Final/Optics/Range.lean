module

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Oscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A chart whose center and logarithmic length may move.
The spatial logarithm stays globally Lipschitz, even at the
outer cutoff where the lengths are large. -/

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

structure Range (E s : ℝ) : Prop where
  one : 1 ≤ E
  pos : 0 < s
  upper : s ≤ E
  lower : s⁻¹ ≤ E

structure At (E s t : ℝ) (c : Point 2) : Prop extends Range E s where
  time : 0 ≤ t
  late : exp t ≤ exp 1 * E^3
  center : ‖c‖ ≤ E

theorem Range.units (h : Range E s) : Units 0 s 0 0 E := by
  have hp := zero_le_one.trans h.one
  have he : E ≤ E^2 := by rw [sq]; exact le_mul_of_one_le_right hp h.one
  have hd : D s 0 = 1 := by simp [D,Q,Source.quadratic,QFTInfra.Foundation.radius]
  have hu : Source.Motion.U s 0 0 = 1 := by simp [Source.Motion.U,hd]
  have hc : Source.Motion.chartScale 0 s 0 = (√s)⁻¹ := by
    simp [Source.Motion.chartScale,Source.Motion.shiftTime,hd]
  refine ⟨h.one,⟨le_rfl,zero_le_one⟩,by simpa using hp,h.pos,h.upper,h.lower,
    by simpa [hu] using h.one,by simpa [hu] using h.one,?_,?_⟩
  · rw [hc,← sqrt_inv]
    exact sqrt_le_iff.mpr ⟨hp,h.lower.trans he⟩
  rw [hc,inv_inv]
  exact sqrt_le_iff.mpr ⟨hp,h.upper.trans he⟩

theorem At.move (h : At E s t c) (x y : Point 2) :
    Single.length t s c x - Single.length t s c y ≤ 2*E*‖x-y‖ := by
  have he := Source.Lattice.log_chord h.toRange.units
    (exp (-t) • (y+c)) (exp (-t) • (x-y))
  rw [← smul_add,show y+c+(x-y) = x+c by abel,norm_smul,Real.norm_of_nonneg (exp_pos _).le] at he
  rw [Single.length,Single.length,add_sub_add_left_eq_sub]
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr h.time)))
    (mul_nonneg (by norm_num) (zero_le_one.trans h.one)))

theorem At.length_spatial (h : At E s t c) (x y : Point 2) :
    |Single.length t s c x - Single.length t s c y| ≤ 2*E*‖x-y‖ :=
  abs_sub_le_iff.mpr ⟨h.move x y,by rw [norm_sub_rev]; exact h.move y x⟩

theorem length_value (hs : 0 < s) (t : ℝ) (c y : Point 2) :
    exp (Single.length t s c y) = exp t + s * exp (-t) * Source.quadratic (y+c) := by
  rw [Single.length,exp_add,exp_log (D_pos hs.le _),D,Q,Source.Motion.quadratic_smul,
    exp_neg]
  field_simp

theorem At.length_nonneg (h : At E s t c) (x : Point 2) : 0 ≤ Single.length t s c x := by
  rw [← one_le_exp_iff,length_value h.pos]
  exact (one_le_exp h.time).trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg h.pos.le (exp_pos _).le) (Source.quadratic_nonneg _)))

end Optics

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
