module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Pressure.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Mesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose a nearby lattice site for every physical point, keeping the actual point measurement. The same box controls the moment test and the separated reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}

open Equator.Quiet.Profile.Transport
open Source.Representation
open Source.Lattice (siteAt)
open Equator.Quiet.Profile.Insertion (expense)
open StatisticalMechanics

def cell (F : Frame) (x : Point 2) := move (siteAt F x) (box (Gradient.radius F))

structure Points (F : Frame) {B : ℝ} (P : Pricing F.ν B) (C : ℝ) : Prop where
  ready : F.Ready P (2*P.U*F.ρ)
  value : ∃ m, Gradient.Value F.ν B C m ∧ m ≤ Gradient.radius F

namespace Points

variable (h : Points F P C)

include h

theorem positive : 0 < C := h.value.choose_spec.1.positive

theorem size : 4*F.ρ ≤ 1 := by
  have hr := h.ready
  linarith only [hr.radius,hr.room,hr.small,hr.smooth]

theorem offset (x : Point 2) : ‖x-F.position (siteAt F x)‖ ≤ F.ρ := by
  rw [← dist_eq_norm,dist_comm]
  exact (F.position_dist x).trans (by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    exact h.ready.large)

theorem covers (x : Point 2) : F.Covers x (cell F x) := by
  have he := Gradient.covers h.ready.large (h.offset x) (siteAt F x)
  rwa [sub_add_cancel] at he

theorem sensor {p : Point 2} (hp : ‖p‖ ≤ F.ρ) : Wall.Sensor F P C p :=
  Gradient.point_input h.ready h.value.choose_spec.1 le_rfl h.value.choose_spec.2 hp

theorem charge (hf : PositiveSource f B) (hx : ‖x-F.position z‖ ≤ F.ρ)
    (hr : 2*P.U*F.ρ ≤ r) (hs : 8*r ≤ 1) :
    Paid (F.region z r) (F.site f) (F.point x) (Wall.pointFee P C * r^(-(3/4:ℝ))) := by
  have he := (h.sensor hx).full hr hs hf z
  rw [← Frame.point_shift,sub_add_cancel] at he
  exact he

theorem fee_pos : 0 < Wall.pointFee P C :=
  add_pos (h.sensor (h.offset 0)).fee_pos (mul_pos P.wall.pos P.spin.positive)

theorem paid (hf : PositiveSource f B) (hx : ‖x-F.position z‖ ≤ F.ρ)
    (hr : 2*P.U*F.ρ ≤ r) (hs : 8*r ≤ 1) :
    Paid (F.region z r) (F.site f) (F.point x) (Wall.pointFee P C / r) := by
  have hp := h.ready.positive.trans_le hr
  refine (h.charge hf hx hr hs).mono ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    ((rpow_le_rpow_of_exponent_ge hp (by linarith only [hs])
      (by norm_num : -(1:ℝ) ≤ -(3/4:ℝ))).trans_eq
      (by rw [rpow_neg hp.le,rpow_one])) h.fee_pos.le

theorem mean (hf : PositiveSource f B) (x : Point 2) :
    |F.mean f (F.point x)| ≤ 8*Wall.pointFee P C := by
  have he := h.paid hf (h.offset x)
    (by linarith only [h.ready.small] : 2*P.U*F.ρ ≤ 1/8) (by norm_num)
  exact (Frame.paid_mean P.free h.ready.smooth hf.toCompactSource hf.nonneg he).trans_eq
    (by ring)

end Points

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
