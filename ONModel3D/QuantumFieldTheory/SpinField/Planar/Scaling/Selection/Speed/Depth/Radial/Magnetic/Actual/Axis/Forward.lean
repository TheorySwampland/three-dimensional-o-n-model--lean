module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Low

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The complete energy-three coordinate removes the last bounded
component of the forward equation. No stronger prior on the candidate is needed. -/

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

open Letter.Packet (joint retraction extends_advance)
open NonGaussian

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Low.Outer v)
    {s}

include hν hS hp hQ he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem Forward.vanish (h : Forward s H) (hB : Bounded v H) : H = 0 := by
  obtain ⟨r',l,z,y,t,hz,_,hy,hb⟩ := Low.basis v.system v.orthogonal
  let c := fun j => (he.observe (hy j).2.1.le (hy j).2.2).some
  have hu (j) : Lowest (y j) :=
    Low.lowest (v := v) hν hS hp hQ (hy j).2.1.le (hy j).2.2
  have hs := Low.Observation.remainder s.reading c
    (fun x hx ha => hb x hx (fun i => complete s ha (hz i)))
  have hr (x) : v.U.C v.estimates (v.U.I v.fixed x) = x :=
    DFunLike.congr_fun (v.U.retract v.estimates) x
  have hi (j : ℤ) : v.U.I v.fixed (H j) ∈ Letter.Packet.high v.U v.estimates
      (LinearMap.pi fun i => (s.reading i).column) (V := fun _ : Fin l => ℝ)
      (fun i => (c i).column) := by
    constructor
    · rw [LinearMap.comp_apply,hr]
    rw [joint,LinearMap.comp_apply,hr]
    exact Prod.ext (funext (h.zero j)) (funext fun i => h.low hB (c i) (hu i) (hy i).2.1 j)
  refine high_zero (v := v) (v.decays hs)
    (extends_advance v.homogeneous v.estimates) (retraction v.U v.estimates)
    (Low.Observation.jointly s.reading c) ?_ hB hi ?_
  · intro x
    simp only [joint,LinearMap.comp_apply,hr]
  intro j
  rw [h.step]
  exact v.U.reduced_apply v.estimates v.homogeneous (H j)

theorem Forward.flat (h : Forward s H) (hd : Axis.diff H = 0) : H = 0 := by
  have hs (j : ℤ) : H (j+1) = H j := sub_eq_zero.mp (congrFun hd j)
  have ht (j : ℤ) : H j = H 0 := by
    induction j using Int.induction_on with
    | zero => rfl
    | succ n ih => exact (hs _).trans ih
    | pred n ih =>
      have hh := hs (-(n:ℤ)-1)
      rw [sub_add_cancel] at hh
      exact hh.symm.trans ih
  refine h.vanish hν hS hp hQ he ?_
  intro k p hp γ hγ
  have hn := size_nonneg v.fixed k p (H 0).val.val
  refine ⟨size v.fixed k p (H 0).val.val + 1,by positivity,fun j => ?_⟩
  rw [ht]
  exact (le_of_lt (lt_add_one _)).trans (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp (by positivity)))

theorem Forward.unique {F : ℤ → State v}
    (h : Forward s (H-F)) (hb : Bounded v H) {n : ℕ} (hf : Axis.diff^[n] F = 0) :
    H = F := by
  apply sub_eq_zero.mp
  refine lower_diff (P := Forward s) (fun _ h => h.diff)
    (fun _ h => h.flat hν hS hp hQ he) h n ?_
  apply (h.iter n).vanish hν hS hp hQ he
  rw [iter_sub,hf]
  exact (congrArg (Bounded v) (sub_zero (Axis.diff^[n] H))).mpr (hb.iter n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
