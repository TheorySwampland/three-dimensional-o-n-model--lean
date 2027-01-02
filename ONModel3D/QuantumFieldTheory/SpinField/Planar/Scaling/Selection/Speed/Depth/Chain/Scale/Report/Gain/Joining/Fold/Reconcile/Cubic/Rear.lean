module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Foot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group.Pattern

/-! The actual inverse chart and all of its signed images meet the placement bounds with a single depth threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Critical Filter Reference Network Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (width_extent)
open Relay.Layout (height point mark)
open Relay.Positive (inner)
open QFTInfra.Foundation (Point radius)
open scoped Classical Topology

variable {κ : Type} {F : Flow.Frame κ} {m j n₀ : ℕ} {R ρ τ : Spacing}

open Network.Flow (Pattern)
open Network.Flow.Mark (Book)
open Network.Flow.Mark.Group (pattern)
open Magnetic.Word.Geometry (Margin Spaced)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Chain.Scale.Report.Gain.Joining.Calibration.Symmetry

theorem spaced_image {ε : ℝ} (a : Group3) {v : Flow.Pattern} (he : Spaced ε v.point) :
    Spaced ε (pattern a v).point := by
  intro i k hik
  change ε+ε < radius (point_linear a.1 (v.point i) - point_linear a.1 (v.point k))
  rw [← map_sub,Cube.radius_spin]
  exact he i k hik

variable {b : Book κ} {ε : ℝ}

theorem rear_margin (hw : F.period = (width m:ℝ)) (hb : b.unit.val ≤ 1)
    (hr : R.val ≤ 1/4096) (he : Margin ε b.inner b.outer)
    (hρ : 64*ρ.val ≤ R.val) (hs : 64*ρ.val ≤ ε)
    (hn : (width m:ℝ)*ρ.val ≤ 1) (n₀ : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ c, ∀ w : (b.outer c).support,
      Shift.Margin m j n₀ ρ (fun i => mark 0 b.unit (Lag.Axis.scale F 0 j)
        ((Pattern.inverted w.val).point i) ((Pattern.inverted w.val).color i)) := by
  filter_upwards [pattern_margin hw hb hr hρ hs hn n₀] with j hj c w
  exact hj (Pattern.inverted w.val) (he.outer c w)
    (fun i => (Pattern.inverted_high w.val i).2.le)

theorem rear_turned_margin (hw : F.period = (width m:ℝ)) (hb : b.unit.val ≤ 1)
    (hr : R.val ≤ 1/4096) (he : Margin ε b.inner b.outer)
    (hρ : 64*ρ.val ≤ R.val) (hs : 64*ρ.val ≤ ε)
    (hn : (width m:ℝ)*ρ.val ≤ 1) (n₀ : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ a : Group3, ∀ c, ∀ w : (b.outer c).support,
      Shift.Margin m j n₀ ρ (fun i => mark 0 b.unit (Lag.Axis.scale F 0 j)
        ((pattern a (Pattern.inverted w.val)).point i)
        ((pattern a (Pattern.inverted w.val)).color i)) := by
  filter_upwards [pattern_margin hw hb hr hρ hs hn n₀] with j hj a c w
  refine hj (pattern a (Pattern.inverted w.val)) (spaced_image a (he.outer c w)) (fun i => ?_)
  change radius (point_linear a.1 ((Pattern.inverted w.val).point i)) ≤ 4
  rw [Cube.radius_spin]
  exact (Pattern.inverted_high w.val i).2.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
