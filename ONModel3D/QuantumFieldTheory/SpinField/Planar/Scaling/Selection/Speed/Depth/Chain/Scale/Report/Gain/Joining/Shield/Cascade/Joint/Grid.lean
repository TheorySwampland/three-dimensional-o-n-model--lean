module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Grid.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import Mathlib.Tactic.Linarith

/-! Round each site and radius on one vanishing mesh. A ball keeps its prescribed support and the rounded radius has the correct physical limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Letter.Packet.Field
open Recovery.Strong
open Critical.Interaction (radius)
open scoped Classical Topology

local notation "Φ" => Field 2
local notation "Ω" => SpinConfiguration 2

variable {μ Q : FieldLaw 2} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {Δ : ℝ}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    {U : Set (Point 2)} {X Y : Field 2 → ℝ}

open Planar.Recovery (location)
open Annulus (region beyond)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection translate)
variable {T : ℝ} {b r R : Spacing} {m : ℕ}

def extent (b r : Spacing) := ⌈r.val / b.val⌉₊

def snap (b : Spacing) (x : Point 2) := (Recovery.Separation.Grid.center b x).choose

theorem round_center (ha : Vanishing a) (x : Point 2) :
    Tendsto (fun k => location (a k) (snap (a k) x)) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) ha
  exact (dist_comm _ _).trans_le (Recovery.Separation.Grid.center _ _).choose_spec

theorem extent_le (b r : Spacing) : r.val ≤ b.val * extent b r :=
  (div_le_iff₀' b.property).mp (Nat.le_ceil _)

theorem location_in {y : Site} (h : location b y ∈ region r) : y ∈ box (extent b r) := by
  refine mem_box_norm.mpr ((mul_le_mul_iff_right₀ b.property).mp ?_)
  rw [← norm_sample_site]
  exact (Collision.norm_le_radius (location b y)).trans
    (le_trans (le_of_lt h) (extent_le b r))

theorem round_radius (ha : Vanishing a) (r : Spacing) :
    Tendsto (fun k => (a k).val * extent (a k) r) atTop (𝓝 r.val) := by
  unfold Vanishing at ha
  have ht : Tendsto (fun k => r.val + (a k).val) atTop (𝓝 r.val) := by
    simpa only [add_zero] using ha.const_add r.val
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun k => extent_le (a k) r) fun k => ?_
  have h := mul_lt_mul_of_pos_left
    (Nat.ceil_lt_add_one (div_nonneg r.property.le (a k).property.le)) (a k).property
  rw [mul_add,mul_div_cancel₀ _ (a k).property.ne',mul_one] at h
  exact h.le

theorem large (ha : Vanishing a) (r : Spacing) :
    Tendsto (fun k => extent (a k) r) atTop atTop := by
  unfold Vanishing at ha
  refine tendsto_atTop.mpr fun n => ?_
  have h : Tendsto (fun k => (a k).val * n) atTop (𝓝 (0:ℝ)) := by
    simpa only [zero_mul] using ha.mul_const (n:ℝ)
  filter_upwards [h.eventually (gt_mem_nhds r.property)] with k hk
  exact Nat.cast_le.mp ((mul_le_mul_iff_right₀ (a k).property).mp
    (le_trans (le_of_lt hk) (extent_le _ _)))

theorem growth (ha : Vanishing a) (h : T * r.val ≤ R.val) :
    ∀ᶠ k in atTop, T * (extent (a k) r : ℝ) ≤ 2 * extent (a k) R := by
  have hh := ((round_radius ha r).const_mul T).eventually_lt
    ((round_radius ha R).const_mul 2) (h.trans_lt (by linarith only [show 0 < R.val from R.property]))
  filter_upwards [hh] with k hk
  rw [mul_left_comm T,mul_left_comm (2:ℝ)] at hk
  exact (mul_le_mul_iff_right₀ (a k).property).mp hk.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
