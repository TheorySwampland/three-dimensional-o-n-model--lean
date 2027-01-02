module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Context
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Place every child displacement inside the same actual measured domain throughout a polynomially long window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record

open Critical Filter Reference Network
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open TreeJet.Adjust (Geometry)
open scoped Classical

variable {κ A : Type} [Fintype A] {m N j B n i g d : ℕ} {R ρ r : Spacing}
    {F : Flow.Frame κ} {b : Book κ} {K : Channel (width m) A} {ε : ℝ}

theorem child_bound (u : ↥(box m)) : ‖u.val‖ ≤ (width m:ℝ) :=
  (mem_box_norm.mp u.property).trans (Nat.cast_le.mpr (by unfold width; omega))

variable [Fintype κ]

theorem centers (h : Geometry F b m g N B R ρ ε)
    (hc : Meet.Mixing.Interior K) (hR : R.val ≤ 1/4096) (hρ : 64*ρ.val ≤ ε) :
    ∀ᶠ j : ℕ in atTop, ∀ (n : ℕ) (r : Spacing), (j:ℝ)^(4*N+8) ≤ r.val →
      (Layout.level F.ratio r n).val ≤ (width m:ℝ)^j → ∀ u : ↥(box m),
      Layout.Context K N j B n u.val R ρ F b ε r := by
  have hh := Layout.context h.level h.width_eq hc h.short h.protect
    (h.large.trans_eq h.ratio.symm) h.ratio h.room hR h.inner h.sensor h.margin hρ 1
  filter_upwards [hh] with j hj n r hr hv u
  exact hj u.val (child_bound u) n r hr (by rwa [one_mul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
