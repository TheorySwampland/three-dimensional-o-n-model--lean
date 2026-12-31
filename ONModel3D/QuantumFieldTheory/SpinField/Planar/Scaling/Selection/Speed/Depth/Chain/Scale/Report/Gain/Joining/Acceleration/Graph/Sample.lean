module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Renewal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift.Covariance

/-! A shifted finite reading is the projected state of a
single unmarked shrunken column whenever its points avoid
the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph

open Network Network.Flow
open Network.Flow.Mark
open Network.Flow.Slot (ValidLocal)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open QFTInfra.Foundation (Point radius)
open Mobius.Table (Kit tree run kids_eq zoom stretch)
open Diagram.Forest (subtree children child_subtree_card_lt)
open Finset
open scoped Classical

variable {κ : Type} [Fintype κ] {K : Kernel 2} {Δ A B u : ℝ} {k : Kit κ}
    {F : Frame κ} {w : Flow.Family}

open Network.Flow.Slot (Room Local Mass Placement armLabel)
open Calibration
open Letter.Period.Magnetic.Placement (translate marks_shift)
variable {a γ : ℝ} {η : Wide} {S : Local F u → Prop} {x : Mass F u} {X : Mobius.Table}
    {h : Room F u η γ} {p : Placement F u}


open Stress (magneticExtension)
open Stress.Insertion.Radial (Space UnitRadius)
open Joint.Change (exterior)
open Mobius.Table (act state)
open Network.Flow.Slot (Block)

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {m : High.Panel h p (Space (magneticExtension K) Δ) U}

open Mobius (Inner)
open Mobius.Table (Clean zoom_zero state_stretch)
open Filter
open scoped Topology

namespace Model

def seed (m : High.Panel h p (Space (magneticExtension K) Δ) U) (k : Kit κ) (x : U) :=
  insert k (m.embed x)

variable (v : Model m k)
include v

theorem clean (x : U) : seed m k x ∈ Clean (Inner 0 1) :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (v.linear.inside i)

theorem sample {n : ℕ} (hn : n ≠ 0) {z : Point 2} (hz : ‖z‖ ≤ 1/6) (x : U)
    (hx : zoom Δ z 1 ((unitStep F Δ ^ n) (seed m k x)) ∈ Clean (Inner 0 1)) :
    Shift.sample m z n x = m.π (state K Δ (zoom Δ z 1 ((unitStep F Δ ^ n) (seed m k x)))) :=
  v.evaluate (v.restore_shift (related_column p v.prints h.fit (m.embed x)) hn hz)
    (.inside hx)

theorem scaled (x : U) (n : ℕ) :
    state K Δ ((unitStep F Δ ^ n) (seed m k x)) = (m.t^n) (m.f (m.embed x)) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    change state K Δ (∑ i, m.embed x i • k.inner i) = m.f (m.embed x)
    rw [v.linear.synth,map_sum]
    exact sum_congr rfl fun _ _ => map_smul _ _ _
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,pow_succ' m.t,mul_apply_eq_comp,← ih]
    rw [v.radial]
    exact state_stretch v.geometry.conformal v.geometry.bounded
      ⟨inv_pos.mpr F.ratio.property,inv_le_one_of_one_le₀ F.ratio_ge⟩
      (shrink_inner (v.clean x) n)

omit v in
theorem through (y : Space (magneticExtension K) Δ) (n : ℕ) :
    m.π ((m.t^n) y) = motion m n (m.π y) := by
  apply m.injective
  rw [motion_read]
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    have hc := m.split.commute ((m.t^n) y)
    rw [_root_.smul_apply,map_smul,_root_.smul_apply] at hc
    rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,← ih]
    exact smul_right_injective _ (mul_pos m.positive h.radius).ne' hc

theorem origin {n : ℕ} (hn : n ≠ 0) (x : U) :
    Shift.sample m 0 n x = motion m n x := by
  have hz : ‖(0:Point 2)‖ ≤ 1/6 := by norm_num
  rw [v.sample hn hz x (by rw [zoom_zero,stretch_one]; exact shrink_inner (v.clean x) n),
    zoom_zero,stretch_one,v.scaled,through,m.project]

theorem continuous_sample {n : ℕ} (hn : n ≠ 0) (x : U) :
    ContinuousAt (fun z => Shift.sample m z n x) 0 := by
  have hx := shrink_inner (F := F) (Δ := Δ) (v.clean x) n
  have he := (translated (Δ := Δ) hx).eventually Set.Subset.rfl open_inner
  have ht := m.π.continuous.continuousAt.comp (continuous_state v.geometry hx)
  refine ht.congr ?_
  filter_upwards [he,Metric.ball_mem_nhds (0:Point 2) (by norm_num : (0:ℝ) < 1/6)] with z hy hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  exact (v.sample hn hz.le x hy).symm

end Model
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph
end
