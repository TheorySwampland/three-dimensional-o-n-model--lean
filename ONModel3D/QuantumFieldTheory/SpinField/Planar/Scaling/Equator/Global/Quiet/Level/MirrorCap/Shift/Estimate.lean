module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Shift.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Shift.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A shift of the future hemisphere in the time direction gives a
linear norm bound for its exponential and a quadratic scalar Taylor
estimate for the pair of hemispheres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Critical.Interaction (radius)
open Sphere (weight_pos weight_integrable smooth_weight weight_le)
open Planar.Recovery.Plane (future)
open Selection.Letter.Packet.Field.Annulus renaming move → shiftField
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Sphere (half whole)
open Real (exp exp_pos)

variable {Q : FieldLaw 2} {c Δ s : ℝ}
    (hu : Stress.UnitCovariance (Q.map fun ω => c • ω) Δ)
    (hm : FirstZero.RegularLaw (Q.map fun ω => c • ω))
    (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hv : MeasurePreserving (shiftField (tick s)) Q.toMeasure Q.toMeasure)

def advance (s : ℝ) (ω : Field 2) := half hu (shiftField (tick s) ω)

def joint (s : ℝ) (ω : Field 2) := advance hu s ω + half hu (zeroMirror ω)

def scale := ‖half hu‖ + 1

theorem scale_pos : 0 < scale hu := by unfold scale; positivity

include hΔ hm

theorem half_tame : Tame Q.toMeasure Level.rate (scale hu) (half hu) := by
  have h := Disk.half_reads hu (dimension hΔ)
  refine h.tame (dimension hΔ) hm (scale_pos hu) ?_
  rw [← h.norm_sq (dimension hΔ),scale]
  exact pow_lt_pow_left₀ (lt_add_one _) (norm_nonneg _) two_ne_zero

include hv in
theorem change_tame (hs : s ∈ Ioc (0:ℝ) 1) :
    Tame Q.toMeasure Level.rate (2*budget Δ*s) (fun ω => advance hu s ω - half hu ω) := by
  obtain ⟨D,B,hD,hB,he⟩ := split_reading hu hΔ hv ⟨hs.1.le,hs.2⟩
  have hσ := mul_pos (budget_pos Δ) hs.1
  obtain ⟨hd,hb⟩ := budget_bound hΔ hs
  rw [mul_assoc]
  refine (Tame.add rate_pos (hD.tame (dimension hΔ) hm hσ hd)
    (negate (hB.tame (dimension hΔ) hm hσ hb))).congr ?_
  have h := Lp.coeFn_sub (Mean.moved hu hv) (half hu)
  rw [he] at h
  have h := (Lp.coeFn_sub D B).symm.trans h
  filter_upwards [h,Mean.moved_ae hu hv] with ω h₁ h₂
  change D ω - B ω = Mean.moved hu hv ω - half hu ω at h₁
  rw [← sub_eq_add_neg,h₁,h₂]
  rfl

include hv in
theorem wave_bound (hs : s ∈ Ioc (0:ℝ) 1) (T : ℝ) :
    (∫ ω, (exp (T*advance hu s ω) - exp (T*half hu ω))^2 ∂Q.toMeasure) ≤
      errorBound (scale hu) (2*budget Δ) T (2*T) * s^2 := by
  have h := half_tame hu hm hΔ
  have k : Tame Q.toMeasure Level.rate (scale hu) (advance hu s) := h.comp hv
  have he := control k h (change_tame hu hm hΔ hv hs) (scale_pos hu)
    (mul_pos two_pos (budget_pos Δ)) hs.1 T (2*T)
    (fun ω => (exp (T*advance hu s ω) - exp (T*half hu ω))^2)
    (((Real.continuous_exp.comp_aestronglyMeasurable (k.measurable.const_mul T)).sub
      (Real.continuous_exp.comp_aestronglyMeasurable (h.measurable.const_mul T))).pow 2)
    (fun ω => (abs_of_nonneg (sq_nonneg _)).trans_le (square T _ _))
  exact (le_abs_self _).trans he.2

include hv hz in
theorem joint_bound (hs : s ∈ Ioc (0:ℝ) 1) (T : ℝ) :
    |∫ ω, exp (T*joint hu s ω) - exp (T*whole hu ω) -
      T * ((advance hu s ω - half hu ω) * exp (T*whole hu ω)) ∂Q.toMeasure| ≤
      errorBound (2*scale hu) (2*budget Δ) T T * s^2 := by
  have h := half_tame hu hm hΔ
  have h₁ : Tame Q.toMeasure Level.rate (2*scale hu) (joint hu s) :=
    Tame.add rate_pos (h.comp hv) (h.comp hz)
  have h₂ : Tame Q.toMeasure Level.rate (2*scale hu) (whole hu) :=
    Tame.add rate_pos h (h.comp hz)
  have hh (ω : Field 2) : joint hu s ω - whole hu ω = advance hu s ω - half hu ω :=
    add_sub_add_right_eq_sub _ _ _
  have h₃ := change_tame hu hm hΔ hv hs
  have hi := Real.continuous_exp.comp_aestronglyMeasurable (h₁.measurable.const_mul T)
  have hj := Real.continuous_exp.comp_aestronglyMeasurable (h₂.measurable.const_mul T)
  refine (control h₁ h₂ (h₃.congr (.of_forall fun ω => (hh ω).symm))
    (mul_pos two_pos (scale_pos hu)) (mul_pos two_pos (budget_pos Δ)) hs.1 T T
    (fun ω => exp (T*joint hu s ω) - exp (T*whole hu ω) -
      T * ((advance hu s ω - half hu ω) * exp (T*whole hu ω)))
    ((hi.sub hj).sub ((h₃.measurable.mul hj).const_mul T)) (fun ω => ?_)).2
  simpa only [hh] using remainder T (joint hu s ω) (whole hu ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift
