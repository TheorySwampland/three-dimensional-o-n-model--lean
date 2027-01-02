module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Aperture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform site bound leaves space for the original reference and all neighboring calibrations. -/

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

theorem outer_point (hw : F.period = (width m:ℝ)) {x : Point 2} (hx : radius x ≤ 4) (j : ℕ) :
    ‖point 0 (Lag.Axis.scale F 0 j) x‖ ≤ 1+4*(width m:ℝ)^j := by
  have h := Relay.Layout.point_upper 0 (Lag.Axis.scale F 0 j) x
  rw [sub_zero,zero_scale hw,mul_comm _ ‖x‖] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((Collision.norm_le_radius _).trans hx) (by positivity)))

theorem outer_space (hw : F.period = (width m:ℝ))
    (h : Relay.Layout.Zone m 1 j 0 R ρ τ (Lag.Axis.scale F 0 j))
    {x : Point 2} (hx : radius x ≤ 4) :
    ‖point 0 (Lag.Axis.scale F 0 j) x‖ + (height τ (Lag.Axis.scale F 0 j):ℝ) + 6*(width m:ℝ)
      ≤ TreeJet.Layout.smallBox m j := by
  have hh := (Relay.Layout.height_le τ (Lag.Axis.scale F 0 j)).trans
    (mul_le_of_le_one_left (Lag.Axis.scale F 0 j).property.le h.short)
  have hl := h.margin.trans (h.thin.trans
    (mul_le_of_le_one_left (Lag.Axis.scale F 0 j).property.le h.unit_le))
  rw [zero_scale hw] at hh hl
  have hb := Nat.one_le_cast (α := ℝ) |>.mpr (width_pos m)
  have hu := le_mul_of_one_le_left (by positivity : 0 ≤ (width m:ℝ)^j) hb
  rw [TreeJet.Layout.smallBox,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_pow]
  linarith only [outer_point hw hx j,hh,hl,hb,hu]

theorem outer_placed (hw : F.period = (width m:ℝ))
    (h : Relay.Layout.Zone m 1 j 0 R ρ τ (Lag.Axis.scale F 0 j))
    {x : Point 2} (hx : radius x ≤ 4) {σ : Spacing}
    (hf : TreeJet.Layout.Fits m 1 j (Relay.Layout.diameter σ τ (Lag.Axis.scale F 0 j))) :
    TreeJet.Layout.Placed m 1 j (Relay.Layout.diameter σ τ (Lag.Axis.scale F 0 j))
      (point 0 (Lag.Axis.scale F 0 j) x) := by
  refine ⟨hf,?_,h.large,le_rfl⟩
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    ((le_add_of_nonneg_right (by positivity : 0 ≤ 6*(width m:ℝ))).trans (outer_space hw h hx))

theorem pattern_margin (hw : F.period = (width m:ℝ)) (hτ : τ.val ≤ 1)
    (hR : R.val ≤ 1/4096) {ε : ℝ} (hρ : 64*ρ.val ≤ R.val) (hs : 64*ρ.val ≤ ε)
    (hn : (width m:ℝ)*ρ.val ≤ 1) (n₀ : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ v : Flow.Pattern, Magnetic.Word.Geometry.Spaced ε v.point →
      (∀ i, radius (v.point i) ≤ 4) →
      Shift.Margin m j n₀ ρ (fun i => mark 0 τ (Lag.Axis.scale F 0 j) (v.point i) (v.color i)) := by
  have h₁ : ρ.val ≤ 1 := by linarith only [hρ,hR]
  have h₂ : (inner ρ).val ≤ 1 := by linarith only [Relay.Positive.inner_le ρ,h₁]
  filter_upwards [outer_zone hw hτ hR hρ,single_fit hw hτ h₁,single_fit hw hτ h₂,
    eventually_ge_atTop (25*width m+1),eventually_ge_atTop n₀]
    with j hj h₃ h₄ h₅ h₆ v hv hx
  refine ⟨h₅,h₆,hn,fun i => outer_placed hw hj (hx i) h₄,
    fun i => outer_placed hw hj (hx i) h₃,fun _ => height_bound hw hτ j,
    fun i => outer_space hw hj (hx i),?_⟩
  intro i k hik
  exact hj.apart (x := v.point i) (y := v.point k)
    (lt_of_le_of_lt (by linarith only [hs,show 0 < ρ.val from ρ.property]) (hv i k hik))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
