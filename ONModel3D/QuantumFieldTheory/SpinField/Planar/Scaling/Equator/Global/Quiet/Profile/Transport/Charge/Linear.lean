module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Charge.Velocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Contraction of the Taylor expansion with the exact discrete
traction. Symmetry and the trace are used on the physical tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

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

open Rigid.Special.WallFilter.Lattice (pair)

def surfaceMap (F : Frame) (u : ℝ) (U : Raw) : (Fin 3 → Site → ℝ) →ₗ[ℝ] Observable where
  toFun := surface F u U
  map_add' v w := by
    have he (i j : Fin 3) (a : Site) :
        Count.commutator (spacing F.t) i (F.clip u) ((v+w) j) a =
        Count.commutator (spacing F.t) i (F.clip u) (v j) a +
        Count.commutator (spacing F.t) i (F.clip u) (w j) a := by
      simp only [Count.commutator_eq,Pi.add_apply]
      ring
    simp only [surface,Count.traction,pair,he,add_smul,Finset.sum_add_distrib]
  map_smul' t v := by
    have he (i j : Fin 3) (a : Site) :
        Count.commutator (spacing F.t) i (F.clip u) ((t • v) j) a =
        t * Count.commutator (spacing F.t) i (F.clip u) (v j) a := by
      simp only [Count.commutator_eq,Pi.smul_apply,smul_eq_mul]
      ring
    simp only [surface,Count.traction,pair,he,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem Laws.surface_dilation (h : Laws F u U L c) :
    surfaceMap F u U (Count.dilation (exp F.t)) = F.flux u := by
  change surface F u U _ = _
  unfold surface
  rw [Count.corrected_flux (F.clip_cut h.place.aperture.1).support h.trace,
    Frame.flux,Frame.defect,h.vector_eq]

theorem Laws.surface_velocity (h : Laws F u U L c) (a : Velocity) (x : Point 2) :
    surface F u U (a.field F x) =
      (∑ j, a.value x j • F.translation u j) + a.weight x • F.flux u +
      (∑ j, a.turn x j • rotation F u a.i j) + a.bend • surface F u U (speed F a.i) := by
  have he (i : Fin 3) : surfaceMap F u U (unitSpeed i) = F.translation u i :=
    unit_balance h.place.aperture.1 h.vector_eq i
  have hr (i j : Fin 3) : surfaceMap F u U (Transport.angular F i j) = rotation F u i j :=
    rotation_balance h.place.aperture.1 h.vector_eq h.symmetric i j
  change surfaceMap F u U _ = _
  rw [a.expand]
  simp only [map_add,map_sum,map_smul,he,hr,h.surface_dilation]
  rfl

def markedMap (F : Frame) (r : ℝ) (z : Site) (f : Point 2 → ℝ) : Observable →ₗ[ℝ] Observable where
  toFun X := F.mask r z f (shift z X)
  map_add' X Y := by rw [QFTInfra.LatticeMaximalCorrelation.shift_add,Frame.mask,add_mul]; rfl
  map_smul' t X := by rw [QFTInfra.LatticeMaximalCorrelation.shift_smul,Frame.mask_smul]; rfl

theorem Laws.marked_surface (h : Laws F u U L c) (a : Velocity) (z : Site)
    (x : Point 2) (r : ℝ) (f : Point 2 → ℝ) :
    let m := markedMap F r z f
    let y := F.position z
    let X := F.point x
    m (surface F u U (a.field F y) * X) =
      (∑ j, a.value y j • m (F.translation u j * X)) + a.weight y • m (F.flux u * X) +
      (∑ j, a.turn y j • m (rotation F u a.i j * X)) +
      a.bend • m (surface F u U (speed F a.i) * X) := by
  intro m y X
  simp only [h.surface_velocity,add_mul,Finset.sum_mul,smul_mul_assoc,map_add,map_sum,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
