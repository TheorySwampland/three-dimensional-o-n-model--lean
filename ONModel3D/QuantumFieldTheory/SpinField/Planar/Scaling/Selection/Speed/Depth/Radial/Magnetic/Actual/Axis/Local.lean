module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Bound

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Correct each spatial layer in a common finite box. The correction
keeps the low readings zero with an explicit uniform layer price. -/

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


open Letter.Packet (Controlled Decays Retraction invisible Extends piece piece_local piece_sum
  piece_absolute Localized frame weight_add)
open MeasureTheory
open Meet.Reading.Orbit renaming weight → stageWeight
open Meet.Reading.Orbit.Moment (price price_nonneg total)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Test v →ₗ[ℝ] V} {π P : Module.End ℝ (Test v)} {x : Test v}


theorem window (h : Retraction π) (hj : Controlled J)
    (he : ∀ y, J (π y) = J y) :
    ∃ (R k p : ℕ) (B : ℝ), 2 ≤ p ∧ 0 ≤ B ∧
      ∀ x ∈ invisible π J, ∃ f : ℕ → Test v,
      (∀ n, f n ∈ invisible π J ∧ Localized (R+n) (f n)) ∧
      HasSum (fun n => (f n).val) x.val ∧
      ∀ n, ‖(f n).val‖ ≤ B * price v.fixed (k+1) p x.val n := by
  obtain ⟨R,L,hR,hL⟩ := frame J
  have hr := hj.read_sum
  obtain ⟨k,p,hp,C,hC,hb⟩ := hj
  obtain ⟨T,hT⟩ := h.extends_L2
  let B := ((regular v.fixed).subtype.comp L).toContinuousLinearMap
  refine ⟨R,k,p,‖T‖ * (1+ ‖B‖ * C * 2),hp,by positivity,?_⟩
  intro x hx
  let f (n) := π (piece x n - L (J (piece x n)))
  refine ⟨f,fun n => ⟨⟨h.square _,?_⟩,?_⟩,?_,?_⟩
  · unfold f
    rw [he,map_sub,hL n _ (piece_local x n),sub_self]
  · exact h.localize _ _ (((piece_local x n).mono (Nat.le_add_left n R)).sub
      ((hR _).mono (Nat.le_add_right R n)))
  · have hu := B.hasSum (hr x)
    rw [hx.2,map_zero] at hu
    have hv := (piece_absolute x).sum
    rw [piece_sum] at hv
    have hw := T.hasSum (hv.sub hu)
    rw [sub_zero,hT,hx.1] at hw
    exact hw.congr_fun fun n => (hT (piece x n - L (J (piece x n)))).symm
  intro n
  have hn : ‖(piece x n).val‖ ≤ price v.fixed (k+1) p x.val n :=
    (Moment.two_le hp (LocalTest.regular_moment (piece x n) p)).trans
      (le_mul_of_one_le_left lpNorm_nonneg (weight_one ..))
  have hc := (hb _).trans (mul_le_mul_of_nonneg_left
    ((piece_local x n).size_le k hp) hC)
  have hh : ‖B (J (piece x n))‖ ≤
      ‖B‖ * (C * (2 * price v.fixed (k+1) p x.val n)) :=
    (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
  unfold f
  rw [← hT,Submodule.coe_sub]
  refine (T.le_opNorm _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans ?_) (norm_nonneg _)
  exact (add_le_add hn hh).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
