module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Recipe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Side
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Read a selected packet in physical coordinates. All smearing
windows fit in one unit reference ball before moving to a facet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Letter.Period.Magnetic
open Filter MeasureTheory
open scoped Topology Classical

namespace Column

variable {Ω Λ E G : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Network.Flow Network.Flow.Slot Calibration.High Acceleration
open Network.Eliminate (low)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "L" => low Q Δ p

open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Mobius (Inner)
open Mobius.Table (Clean Converges state monic)
open Equator.Rigid (normalizedKernel)
open Stress.Geometry (continuous_radius)

variable {n : ℕ}

local notation "K" => normalizedKernel Q
local notation "R" => QFTInfra.Foundation.radius

open Letter.Period.Magnetic.Initial
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Points)
open Finset

variable (t : Kit X.F u Δ η)

open Reference.Observation (sine sine_bound)
open Letter.Packet.Field.Plane (mirrorField mirror_apply mirrorTest)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open Stress (ConformalLaw)

variable {X t} {s : Resolution}


def windowRadius : Spacing := ⟨1,one_pos⟩

namespace Packet

variable (c : Packet X t n)

def probe (i : Fin n) : Sample windowRadius := by
  let f := t.leg (c.color i)
  let b := c.box.center i
  let r := c.box.scale i
  have hf := (t.support (c.color i)).compact
  refine ⟨move Δ r b f,Transformation.Similarity.test_compact 1 (by simp) b r Δ hf,?_⟩
  have hi : 0 < r.val := r.property
  let T (x : Point 2) := r.val • x + b
  have ht : Continuous T := by unfold T; fun_prop
  have hs : tsupport ⇑(move Δ r b f) ⊆ T '' tsupport ⇑f := by
    refine closure_minimal ?_ (hf.isCompact.image ht).isClosed
    intro y hy
    obtain ⟨x,rfl⟩ := Planar.Recovery.Smooth.Exterior.Ball.shift_onto hi b y
    refine ⟨x,subset_tsupport _ ?_,rfl⟩
    intro hx
    exact hy ((move_apply Δ r b f x).trans (by rw [hx,smul_zero]))
  refine hs.trans ?_
  rintro _ ⟨x,hx,rfl⟩
  have hq : t.q ≤ u := (lt_add_of_pos_right _ (mul_pos
    (zero_lt_one.trans_le t.layout.protect) t.layout.pos)).le.trans t.layout.room.le
  have hn := (mem_closedBall_zero_iff.mp (t.support (c.color i) hx)).trans hq
  have h : ‖T x‖ ≤ u := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul_of_nonneg hi.le,add_comm]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hn hi.le) ‖b‖).trans (c.box.inside i)
  change R (T x) ≤ 1
  linarith only [h,Current.Multiple.radius_le_norm (T x),t.layout.small]

def factor := ∏ i, (X.F.ends.unit.val / (c.box.scale i).val)^Δ

def budget := |c.factor| * ∏ i, ((c.frequency i).val.val)⁻¹

def read (f : Sample windowRadius → SpinTest 2) (ω : Field 2) : ℝ :=
  c.factor * ∏ i, sine (c.frequency i).val.val (ω (f (c.probe i)))

theorem bound (f : Sample windowRadius → SpinTest 2) (ω : Field 2) :
    |c.read f ω| ≤ c.budget := by
  rw [read,budget,abs_mul,Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => sine_bound (c.frequency i).property _))
    (abs_nonneg _)

end Packet
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
