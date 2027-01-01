module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mask.Nested
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The small aperture at the sensor misses the stress guard. The
final field price can be taken on the same box as the initial
Taylor replacement, including the displaced stress mask. -/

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

structure Room (F : Frame) (z w : Site) (b u r : ℝ) : Prop where
  positive : 0 < b
  fine : 1 ≤ b*exp F.t
  gap : 16*b ≤ dist (F.position z) (F.position w)
  small : 4*b ≤ u
  large : dist (F.position z) (F.position w) + 4*u ≤ r

theorem Room.order (h : Room F z w b u r) : b ≤ u ∧ u ≤ r := by
  constructor <;> linarith only [h.positive,h.gap,h.small,h.large]

theorem region_bound (hu : 0 < u) (hl : 1 ≤ u*exp F.t) (hz : w ∈ F.region z u) :
    dist (F.position w) (F.position z) ≤ 9*u := by
  have he := (F.moved_iff ..).mp hz
  rw [← mul_le_mul_iff_of_pos_right (exp_pos F.t)]
  linarith only [he,hl,Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*u*exp F.t)]

theorem Room.region (h : Room F z w b u r) : F.region w u ⊆ F.region z r := by
  intro t ht
  have hu := h.positive.trans_le h.order.1
  have hl := h.fine.trans (mul_le_mul_of_nonneg_right h.order.1 (exp_pos _).le)
  have he := region_bound hu hl ht
  have hm := dist_triangle (F.position t) (F.position w) (F.position z)
  rw [dist_comm (F.position w) (F.position z)] at hm
  refine (F.moved_iff ..).mpr (le_trans ?_ (Nat.le_ceil _))
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  linarith only [he,hm,h.large,h.gap,hu,h.positive]

theorem Room.clear (h : Room F z q.x b u r) (hq : F.Fits q b) (hρ : 0 < F.ρ) :
    F.region z b ⊆ F.region z r \ q.guard := by
  intro t ht
  refine Finset.mem_sdiff.mpr ⟨F.region_mono z (h.order.1.trans h.order.2) ht,fun he => ?_⟩
  have hm := dist_triangle (F.position z) (F.position t) (F.position q.x)
  rw [dist_comm (F.position z) (F.position t)] at hm
  linarith only [hm,region_bound h.positive h.fine ht,hq.close he,h.gap,
    h.positive,hρ,exp_pos (-F.t)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Mask
end
