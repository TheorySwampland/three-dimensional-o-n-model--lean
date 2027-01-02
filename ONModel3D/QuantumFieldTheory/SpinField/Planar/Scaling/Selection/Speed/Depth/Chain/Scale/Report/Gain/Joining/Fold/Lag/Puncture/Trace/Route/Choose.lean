module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Placement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the same magnetic growth exponent and wired constant before setting the cost per block. The block pays also for transfer between the two free references. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Route

open Real Filter WordJet
open Expense (Price Position)
open Wedge (unit unit_pos)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open TreeJet.Elevation (height)
open Relay.Layout (Placed)
open scoped Classical Topology

variable {ν : State} {m j d a l R N L n k : ℕ} {α C ε M K B η : ℝ} {p : Site}
    {w : Price ν m ε}

theorem choose (a : Growth ν α C) (hm : 1 < width m) (he : 0 < ε) (M : ℝ) :
    ∃ w : Price ν m ε, w.exponent = α ∧ w.C = C ∧ 18*M ≤ exp (ε*w.q) := by
  obtain ⟨W,hW,hf⟩ := Equator.Window.Ramp.Budget.Trial.Wired.first_of_twist a
    Current.bounded_twist
  have ha := tendsto_pow_atTop_atTop_of_one_lt hm
  have hb := tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop he)
  obtain ⟨q,hq,hc,hM⟩ := ((ha.eventually_ge_atTop 16).and
    ((hb.eventually_ge_atTop (64*W*C+1)).and (hb.eventually_ge_atTop (18*M)))).exists
  let D := C*(2*(width m:ℝ)^q)
  have hC := a.constant_pos
  have hw := width_pos m
  have hD : 0 < D := by unfold D; positivity
  let δ := min (1/2) (1/(4*D))
  refine ⟨⟨α,C,a,W,hW,hf,he,q,hq,hc,δ,lt_min (by norm_num) (by positivity),
    min_le_left ..,?_⟩,rfl,rfl,hM⟩
  change 4 * δ * D ≤ 1
  rw [mul_comm 4,mul_assoc]
  exact (le_div_iff₀ (by positivity : 0 < 4*D)).mp (min_le_right ..)

theorem count (w : Price ν m ε) (h : Placed m N j d p) (hn : w.step^n ≤ d) :
    w.q*n ≤ 2*j ∧ n ≤ 2*j := by
  have hj : j ≤ width m^j := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h.room.base _)
  have hq : 1 ≤ w.q := by
    by_contra! he
    have ht := w.jump
    rw [show w.q = 0 by omega,pow_zero] at ht
    omega
  have hs : w.q*n ≤ 2*j := by
    apply (Nat.pow_le_pow_iff_right h.room.base).mp
    rw [pow_mul,two_mul,pow_add]
    exact hn.trans (h.limit.trans (Nat.mul_le_mul_right _ hj))
  exact ⟨hs,(Nat.le_mul_of_pos_left n hq).trans hs⟩

theorem unit_decreases (a : Growth ν α C) (hd : l ≤ d) (L : ℕ) :
    unit ν L d ≤ unit ν L l :=
  div_le_div_of_nonneg_right
    (Real.sqrt_le_sqrt (NonGaussian.Threshold.axial_antitone a.free (Nat.mul_le_mul_right _ hd)))
    (leg_pos a.free _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Route
end
