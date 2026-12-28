module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Variance.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Variance.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Variance

/-! The common-pair test for the finite homogeneous periodic field.
The finite-volume estimate does not require differentiating an
infinite-volume state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Variance

open MeasureTheory Filter NonGaussian Threshold Qualification StatisticalMechanics
open IntegerCharge.Growth.History (State)
open PhaseDiagram.Threshold (Side Cube project)
open Pair.Tape (Draw law overlap repeated)
open scoped Classical Topology

set_option synthInstance.maxSize 1024

variable {ν : State} {C h : ℝ} {s : ℕ} {L : Side}

theorem residual_eq (hh : 0 ≤ h) (x : Cube L) :
    residual (R := rotor L hh) x = Twist.Return.centered (rotor L hh) (U L h) x := by
  funext ω
  rw [residual,Trail.periodic_moment]
  rfl

theorem cost (hh : 0 < h) (hp : Set.InjOn (project L) (box s : Set Site)) :
    let R := rotor L hh.le
    variation R + Contact.collision R ≤ 2 * (overlap R).close (project L) s +
      Fintype.card (Cube L) * budget L s h := by
  intro R
  rw [expand]
  have he (x : Cube L) : residual (R := R) x = Twist.Return.centered R (U L h) x :=
    residual_eq hh.le x
  simp only [he]
  let W (x y : Cube L) := (∫ ω, Twist.Return.centered R (U L h) x ω *
      Twist.Return.centered R (U L h) y ω ∂law R) + repeated ![x,y] R
  exact sum_bound (overlap R).pair W (Twist.Return.near hh) (Twist.Return.far hh) hp

theorem finite (hh : 0 < h) (hm : 0 ≤ m L h)
    (hp : Set.InjOn (project L) (box s : Set Site))
    (hd : (overlap (rotor L hh.le)).close (project L) s ≤
      Fintype.card (Cube L) * (C * ((s:ℝ)^3 * amplitude ν s ^ 4))) :
    (h * ∑ z, periodicResponse L h z) ^ 4 ≤ envelope ν C L s h := by
  let R := rotor L hh.le
  let v : ℝ := Fintype.card (Cube L)
  have hv : 0 < v := Nat.cast_pos.mpr Fintype.card_pos
  have hb : (∫ ω, center ω ^ 2 ∂law R) ≤ 3 * (v * (h * m L h)) := by
    refine (Score.variance L hh).trans_eq ?_
    unfold v m
    ring
  have ht := slope_square (rotor L hh.le) (fun x => Twist.Return.first_mean _ x)
  have ha : 2 * h * (Fintype.card (Cube L) * m L h) = 2 * (v * (h * m L h)) := by
    unfold v
    ring
  have he : Score.firstValue (rotor L hh.le) 1 1 = 2 * (v * (h * m L h)) :=
    (Score.first_field L hh.le).trans ha
  rw [he] at ht
  simp only [Score.periodic_slope,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  exact normalize hv (mul_nonneg hh.le hm) (variation_nonneg R) ht hb (cost hh hp) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Variance
end
