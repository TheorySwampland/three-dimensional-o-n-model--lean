module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mask.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Charge.Action
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The lattice annulus sits outside two guard radii. Sum the
pointwise displacement cost while the tensors retain their signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Mask

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open Insertion (Frame kernel kernel_smooth kernel_compact kernel_zero PositiveSource Pricing expense)
open scoped Topology ContDiff

variable {F : Frame} {ρ B C K : ℝ} {x y : Point 2} {i : Fin 3}
    {z : Site} {D : Finset Site}
open Selection.Observation.Estimate.Single (spin)
open Insertion (Rate rate)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
variable {ν : State} {u M : ℝ} {n : ℕ} {f : Point 2 → ℝ}

open Price (Paid)
open Frame (transferCost transferCost_pos)
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Rigid.Special.Source.Flux (speed)
open Rigid.Special.Source.Insertion (point_bounded)

variable {P : Pricing F.ν B} {d r v L H b : ℝ} {U : Raw} {X : Observable}
    {c : Costs F.ν} {j : Fin 3}

variable {Y : Observable} {A : Site → ℝ}
open Price (Hole Packing Charged)
open Insertion (cut cut_one cut_zero CompactSource)
variable {p q : Hole} {w : Site} {I J : Finset Site}
variable {g : Gauge F.ν B} {T : Count.Table}
variable {a : Velocity}
open Insertion (Edge)
open QFTInfra.LatticeMaximalCorrelation (shift_shift)

theorem sum_paid {ι : Type*} (s : Finset ι) {f : ι → Observable}
    (h : ∀ z ∈ s, Paid D A (f z) C) : Paid D A (∑ z ∈ s, f z) (s.card * C) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Paid.zero D A
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx,Finset.card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (_ * C)]
    exact (h x (Finset.mem_insert_self ..)).add (ih fun _ hz => h _ (Finset.mem_insert_of_mem hz))

theorem annulus_room (hu : 0 < u) (hr : 36*u ≤ r) (hf : 128 ≤ u*exp F.t)
    (hw : w ∈ Count.annulus (core F u)) (z : Site) :
    Room F z (z+w) (u/128) u r := by
  have he : dist (F.position z) (F.position (z+w)) = ‖w‖/exp F.t := by
    rw [Frame.position_add,dist_self_add_right,Frame.position_norm]
  have hlo : u/8 ≤ ‖w‖/exp F.t := by
    rw [le_div_iff₀ (exp_pos _)]
    have hh := (Count.mem_annulus.mp hw).2
    unfold core at hh
    linarith only [hh,(Count.inner_bounds hf).2.2,hf]
  have hhi : ‖w‖/exp F.t ≤ 32*u := by
    rw [div_le_iff₀ (exp_pos _),mul_assoc]
    exact Count.inner_outer hf hw
  refine ⟨by positivity,by linarith only [hf],?_,by linarith only [hu],?_⟩
  · rw [he]; linarith only [hlo]
  rw [he]
  linarith only [hhi,hr]

def layerTerm (F : Frame) (u : ℝ) (z : Site) (f : Point 2 → ℝ)
    (x : Point 2) (Y : Observable) (w : Site) :=
  F.mask u (z+w) f (shift (z+w) Y * shift z (F.point x))

def openedLayer (F : Frame) (u : ℝ) (z : Site) (f : Point 2 → ℝ)
    (x : Point 2) (Y : Observable) (k : Site → ℝ) :=
  ∑ w ∈ Count.annulus (core F u), k w • layerTerm F u z f x Y w

theorem central_layer (F : Frame) (u r : ℝ) (z : Site) (f : Point 2 → ℝ)
    (x : Point 2) (Y : Observable) (k : Site → ℝ) :
    markedMap F r z f (Count.layer (core F u) k Y * F.point x) =
      ∑ w ∈ Count.annulus (core F u),
        k w • F.mask r z f (shift (z+w) Y * shift z (F.point x)) := by
  simp only [Count.layer,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul]
  refine Finset.sum_congr rfl fun w _ => ?_
  change k w • F.mask r z f (shift z (shift w Y) * shift z (F.point x)) = _
  rw [shift_shift]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Mask
end
