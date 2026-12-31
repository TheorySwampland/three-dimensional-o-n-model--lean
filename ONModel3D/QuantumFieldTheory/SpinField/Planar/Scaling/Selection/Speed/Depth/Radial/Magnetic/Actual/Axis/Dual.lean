module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Bound

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The zero-mass reverse equation has no nonzero two-sided solutions
of subexponential cost. A constant solution vanishes even without a cost estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis

open Critical Filter Module Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (unitTest average)
open LocalTest (regular)
open Letter.Packet.Field (Model)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)


open Real (exp)
open Letter.Period.Local.Control (size_sub)
open Letter.Center.Test (orbit orbit_zero orbit_succ commute poisson green)
open Meet.Reading.Orbit.Moment (size size_nonneg)

variable {v} {H : ℤ → State v} {G : ℤ → Dual ℝ (Test v)}


structure Backward (g : ℤ → Dual ℝ (Test v)) : Prop where
  mass : ∀ j, g j (unitTest v.estimates) = 0
  step : ∀ j x, g j x = g (j+1) (LocalTest.reverse v.estimates x)

theorem Backward.diff (h : Backward G) : Backward (diff G) := by
  constructor
  · intro j
    simp [Axis.diff,h.mass]
  intro j x
  exact congrArg₂ (· - ·) (h.step (j+1) x) (h.step j x)

theorem Backward.iter (h : Backward G) (n : ℕ) : Backward (Axis.diff^[n] G) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.diff

theorem Backward.flat (h : Backward G) (hd : Axis.diff G = 0) : G = 0 := by
  funext j
  refine LinearMap.ext fun x => ?_
  have he : G (j+1) = G j := sub_eq_zero.mp (congrFun hd j)
  have hp := (poisson v.estimates).inverse x
  rw [← commute] at hp
  have ht := congrArg (G j) hp
  rw [map_sub,map_sub,map_smul,h.mass,smul_zero,sub_zero] at ht
  have hs := h.step j (green v.estimates x)
  rw [he] at hs
  exact ht.symm.trans (sub_eq_zero.mpr hs)

theorem Backward.pass (h : Backward G) (j : ℤ) (x : Test v) (n : ℕ) :
    G j x = G (j+n) (orbit v.estimates x n) := by
  induction n with
  | zero => simp [orbit_zero,h.mass]
  | succ n ih =>
    rw [ih,h.step (j+n),orbit_succ,Int.natCast_succ,add_assoc]

theorem Backward.zero (h : Backward G) (hp : Priced v G) : G = 0 := by
  obtain ⟨k,p,hp,hc⟩ := hp
  obtain ⟨r,B,hr,hu,hB,ht⟩ := Moment.decay v.estimates k p hp
  funext j
  refine LinearMap.ext fun x => ?_
  change G j x = 0
  apply abs_nonpos_iff.mp
  refine vanish hr hu j ?_
  intro γ hγ
  obtain ⟨C,hC,hf⟩ := hc γ hγ
  have hs := size_nonneg v.fixed (Orbit.input k) (2*p) x.val
  refine ⟨C * B * size v.fixed (Orbit.input k) (2*p) x.val,by positivity,fun n => ?_⟩
  rw [h.pass j x n]
  refine (hf _ _).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (right_growth hγ.le j n) hC.le)
    (ht n x) (size_nonneg ..) (by have := growth_pos γ j; positivity)).trans_eq ?_
  ring

theorem Backward.unique {F : ℤ → Dual ℝ (Test v)}
    (h : Backward (G-F)) (hp : Priced v G) {n : ℕ} (hf : Axis.diff^[n] F = 0) :
    G = F := by
  apply sub_eq_zero.mp
  refine lower_diff (P := fun g => Backward (v := v) g)
    (fun _ h => h.diff) (fun _ h => h.flat) h n ?_
  apply (h.iter n).zero
  rw [iter_sub,hf,sub_zero]
  exact hp.iter n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
