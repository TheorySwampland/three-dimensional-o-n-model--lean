module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Rotation.Reflection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Ring

/-! A general affine surface is local on its own wall and
can be multiplied by any marked observable on the inner cube.
The volume and the three inverse powers in the tensor cancel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open QFTInfra.Foundation (Point)
open Insertion (Frame Entries Rate Edge SensorWall)
open Rigid.Special.WallFilter
open Rigid.Special.WallFilter.Lattice (pair)
open Rigid.Special.Source.Flux (position_cubic clip_cubic sites_add)
open Mesh.Grid.Cube (sites direction_unit)
open Selection.Observation.Estimate.Single (spin gain)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open Real (exp)

variable {F : Frame} {ν : State} {u P K H L α C : ℝ} {U : Raw}
    {i j : Fin 3} {X : Observable}
open Rigid.Special.Source.Flux (layer_price layer_support speed speed_bound)
open Rigid.Special.Source.Insertion (point_bounded)
open Thermal.Exclusion.Wall.Prediction (Pin pin)
open Real Set
variable {v D B N : ℝ} {x : Point 2} {r : ℕ} {Y : Observable}

def core (F : Frame) (u : ℝ) := Count.inner (exp F.t) u

def slabCost (E : Count.Estimate ν) (C H B P : ℝ) :=
  9 * (max E.B (C^2) * (Count.volumeCost * (H*B) * P))

structure Slab (F : Frame) (u α : ℝ) (X : Observable) (L : ℝ) : Prop where
  localize : Count.Local F.ν α (4096 * core F u) X L
  product : ∀ {Y : Observable} {r : ℕ}, 4096 * core F u ≤ r →
    IsBoundedObservable Y → DependsOn Y (box (core F u) : Set Site) →
    prediction (X*Y) r ≤ L * prediction Y (core F u)

theorem slabCost_pos (E : Count.Estimate ν) (C : ℝ) (hH : 0 < H)
    (hB : 0 < B) (hP : 0 < P) : 0 < slabCost E C H B P := by
  have := Count.volumeCost_pos
  have := E.positive
  unfold slabCost
  positivity

theorem surface_slab (E : Count.Estimate F.ν) (hC : 0 < C) (hc : Pin C)
    (h : Edge H) (hH : 0 < H) (hu : 0 < u) (hR : 128 ≤ u*exp F.t)
    (ht : Entries (exp F.t) u P (Count.corrected (spacing F.t) U F.A))
    {w : Fin 3 → Site → ℝ} (hB : 0 ≤ B)
    (hw : ∀ j z, ‖z‖ ≤ 33*(u*exp F.t) → |w j z| ≤ B*u) :
    Slab F u E.α (surface F u U w) (slabCost E C H B P) := by
  have hP := (mul_nonneg (pow_nonneg hu.le _) (prediction_nonneg ..)).trans (ht.price 0 0)
  have hd := Count.volumeCost_pos
  let D := Count.volumeCost * (H*B) * P
  have hD : 0 ≤ D := by unfold D; positivity
  constructor
  · refine (F.local_traction E h hH hu hR ht hB hw).mono ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left ..) hD) (by norm_num)
  intro Y r hr hy hs
  let T := Count.corrected (spacing F.t) U F.A
  let X := fun j i => Count.layer (core F u)
    (Count.commutator (spacing F.t) i (F.clip u) (w j)) (T i j)
  have hb (j i) := (bounded_layer (ht.scalar i j).bounded (core F u)
    (Count.commutator (spacing F.t) i (F.clip u) (w j))).mul hy
  have hp (j i) : prediction (X j i * Y) r ≤ max E.B (C^2) * D * prediction Y (core F u) := by
    let f := Count.commutator (spacing F.t) i (F.clip u) (w j)
    have ha : Count.charge (core F u) f (T i j) ≤ D := by
      refine (Count.charge_le (exp_pos _) hR (mul_nonneg hH.le hB)
        (fun _ hz => F.surface_bound h hH hu hR i (hw j) hz) (T i j)).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (ht.price i j)
        (mul_nonneg hd.le (mul_nonneg hH.le hB)))
      unfold T
      ring
    exact (layer_price hC hc (Count.inner_bounds hR).1 hr (ht.scalar i j).bounded hy
      (ht.support i j) hs f).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right ..) ha (Count.charge_nonneg ..) (by positivity)) (prediction_nonneg ..))
  simp only [surface,Count.traction,F.surface_pair hu hR,Finset.sum_mul]
  refine (prediction_finsetSum_le r _ (fun j => .finsetSum _ (hb j) _) _).trans ?_
  have he (j) := (prediction_finsetSum_le r _ (hb j) Finset.univ).trans
    (Finset.sum_le_sum fun i _ => hp j i)
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => he j).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  unfold D slabCost
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
