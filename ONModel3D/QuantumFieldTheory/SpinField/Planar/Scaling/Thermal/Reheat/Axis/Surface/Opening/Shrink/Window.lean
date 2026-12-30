module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Shrink.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Localization
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Reverse

/-! Compact portions of the true lattice face lie in fixed
rectangular boxes contained in arbitrarily thin strips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Shrink

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open StatisticalMechanics
open Recovery.Plane.Transport
open Recovery.Plane (face face_le)
open Recovery.Plane.Footprint (planeLift)
open Recovery.Plane.Footprint.Exterior.Grid (sites)
open Recovery.Plane.Footprint.Exterior.Remote (cut)
open Recovery.Plane.Local (neighborhood rectangle width)
open Recovery.Strong.Magnetic (info info_le info_mono)
open Recovery.Cell (information)
open Recovery (location)
open Selection.Letter.Packet.Field.Plane (normal thickness zeroRecord zeroRecord_le)
open Selection.Letter.Packet.Field.Plane.Projection (strip)
open QFTInfra.Foundation (Point)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono lpMeas_iInf)
open scoped Topology

def ribbon (k : ℕ) := strip normal 0 (thickness k)

private theorem anti : Antitone (fun k => info (ribbon k)) := by
  intro i j hij
  refine info_mono (fun x hx => ?_)
  have hd : thickness j ≤ thickness i := Recovery.Plane.Local.width_antitone hij
  exact ⟨(sub_le_sub_left hd 0).trans_lt hx.1, hx.2.trans_le (add_le_add_right hd 0)⟩

theorem decreasing {μ : FieldLaw 2} (x : Lp ℝ 2 μ.toMeasure) :
    Tendsto (fun k => (record μ.toMeasure (info_le (ribbon k))).starProjection x)
      atTop (𝓝 ((record μ.toMeasure zeroRecord_le).starProjection x)) := by
  exact Recovery.Separation.Boundary.Reverse.projection
    (fun k => record μ.toMeasure (info_le (ribbon k))) (record μ.toMeasure zeroRecord_le)
    (fun _ _ h => lpMeas_mono _ (anti h))
    (lpMeas_iInf _ (fun _ => info_le _) anti).symm x

def window (m k : ℕ) : Set (Point 2) :=
  neighborhood ⟨-(m:ℝ),-(m:ℝ)⟩ ⟨m,m⟩ k

theorem rectangular (m k : ℕ) : Recovery.Block.Unit.Rectangular (window m k) :=
  Recovery.Plane.Local.neighborhood_rectangular (z := ⟨-(m:ℝ),-(m:ℝ)⟩) (w := ⟨m,m⟩)
    (neg_nonpos.mpr (Nat.cast_nonneg m) |>.trans (Nat.cast_nonneg m))
    (neg_nonpos.mpr (Nat.cast_nonneg m) |>.trans (Nat.cast_nonneg m)) k

theorem within (m k : ℕ) : window m k ⊆ ribbon k := by
  intro x hx
  have hx' : 0 + -width k < x 0 ∧ x 0 < 0 - -width k := hx 0
  change 0 - width k < x 0 ∧ x 0 < 0 + width k
  simpa only [sub_eq_add_neg,neg_neg] using hx'

theorem observed (a : Spacing) (m k : ℕ) :
    information (sites a (cut Set.univ m)) ≤ information (location a ⁻¹' window m k) := by
  rw [Recovery.Cell.information_eq,Recovery.Cell.information_eq]
  refine CenterPlane.observed_mono ?_
  rw [Recovery.Plane.Footprint.Exterior.Grid.sites_eq]
  refine Set.preimage_mono ?_
  unfold window
  have h : -(m:ℝ) ≤ (m:ℝ) := (neg_nonpos.mpr (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  rw [Recovery.Plane.Local.neighborhood_eq (z := ⟨-(m:ℝ),-(m:ℝ)⟩) (w := ⟨m,m⟩) h h k]
  refine Set.Subset.trans (Set.image_mono ?_) (Metric.self_subset_thickening (Recovery.Plane.Local.width_pos k) _)
  intro z hz
  have hn := Metric.mem_closedBall.mp hz.2
  rw [dist_zero_right] at hn
  exact ⟨abs_le.mp (z.abs_re_le_norm.trans hn),abs_le.mp (z.abs_im_le_norm.trans hn)⟩

theorem all_sites (a : Spacing) : information (sites a Set.univ) = face := by
  rw [Recovery.Cell.information_eq]
  have hs : sites a Set.univ = Stiffness.Markov.level 0 0 := by
    ext x
    simp only [Recovery.Plane.Footprint.Exterior.Grid.mem_sites,Set.mem_univ,and_true]
    rfl
  rw [hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Shrink
end
