module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Experiment.Basis

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Each lower energy coordinate is expansive. Subexponential growth
at the future end forces it to vanish. -/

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


open Letter.Packet.Field
open Letter.Packet.Field.Low (Observation Setup)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Stress.Insertion.Radial (Lowest)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace

variable {r : ℕ} (s : Setup v r)

structure Forward (h : ℤ → State v) : Prop where
  step : ∀ j, h (j+1) = v.U.reduced v.homogeneous v.estimates (h j)
  zero : ∀ j i, (s.reading i).column (h j) = 0

variable {s}

theorem Forward.diff (h : Forward s H) : Forward s (diff H) := by
  constructor
  · intro j
    rw [Axis.diff,Axis.diff,map_sub]
    exact congrArg₂ (· - ·) (h.step (j+1)) (h.step j)
  intro j i
  rw [Axis.diff,map_sub,h.zero,h.zero,sub_zero]

theorem Forward.iter (h : Forward s H) (n : ℕ) : Forward s (Axis.diff^[n] H) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.diff

theorem Forward.low (h : Forward s H) (hp : Bounded v H)
    {d : ℝ} {w : space Q Δ} (a : Observation v d w)
    (hw : Lowest w) (hd : d < 3) (j : ℤ) : a.column (H j) = 0 := by
  let c := Low.Observation.factor m d
  have hc : 1 < c := by
    have hu := one_lt_two.trans v.wide
    have he := Real.rpow_lt_rpow_of_exponent_lt hu hd
    rw [Real.rpow_ofNat] at he
    exact (one_lt_inv_mul₀ (Real.rpow_pos_of_pos (zero_lt_one.trans hu) d)).mpr he
  have h₀ := zero_lt_one.trans hc
  have he (n : ℕ) : a.column (H j) = (c⁻¹)^n * a.column (H (j+n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ,← add_assoc,h.step,a.reduced hw,smul_eq_mul,pow_succ,
        mul_assoc,inv_mul_cancel_left₀ h₀.ne',← ih]
  refine norm_le_zero_iff.mp (vanish (inv_pos.mpr h₀) (inv_lt_one_of_one_lt₀ hc) j ?_)
  intro γ hγ
  obtain ⟨B,hB,hb⟩ := hp 3 2 le_rfl γ hγ
  have ha := a.cost_nonneg
  refine ⟨a.cost * B,by positivity,fun n => ?_⟩
  rw [he n,norm_mul,Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr h₀.le) n)]
  have hu := (a.read_bound (H (j+n)).val).trans
    (mul_le_mul_of_nonneg_left ((hb _).trans
      (mul_le_mul_of_nonneg_left (right_growth hγ.le j n) hB.le)) ha)
  exact (mul_le_mul_of_nonneg_left hu (pow_nonneg (inv_nonneg.mpr h₀.le) n)).trans_eq (by ring)

theorem complete (s : Setup v r) {x : space Q Δ} (h : ∀ i, ⟪x,s.vector i⟫ = 0)
    {z : space Q Δ} (hz : z ∈ fixedEigen v.system v.orthogonal 3) : ⟪x,z⟫ = 0 := by
  let V := fixedEigen v.system v.orthogonal 3
  let B := s.orthonormalBasis
  have he : ∑ i, B.repr ⟨z,hz⟩ i • (B i).val = z := by
    simpa only [map_sum,map_smul] using! congrArg V.subtype (B.sum_repr ⟨z,hz⟩)
  rw [← he,inner_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [real_inner_smul_right,show (B i).val = s.vector i from s.orthonormalBasis_vector i,
      h,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
