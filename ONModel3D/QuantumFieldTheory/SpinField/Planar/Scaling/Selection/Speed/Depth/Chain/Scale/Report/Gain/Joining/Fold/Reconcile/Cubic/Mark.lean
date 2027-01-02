module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Mark

/-! The signed mark is evaluated at its transported point. Its independent
normalizing pair always uses the original coordinate axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Reference Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Spin (carry)
open Survey (Index shell)
open scoped Classical

variable {A : Type} {β : Group3 →* Equiv.Perm A} {μ : Fin 2 → A → ℝ}

variable [Fintype A] {m G H : ℕ} {K : Channel (width m) A}
    {a : Group3} {w w' : List Signal.Mark} (p : Matching a w w')

theorem Matching.marker (hμ : Colored β μ) (i : Index w) (ω : Site → A) :
    Survey.marker K (shell m G H) μ w' (p.order i) (fun z => carry β a ω z.val) =
      a.2.sign (w.get i).2.2 * Survey.marker K (shell m G H) μ w i (fun z => ω z.val) := by
  change μ (w'.get (p.order i)).2.2 (carry β a ω (w'.get (p.order i)).1) = _
  rw [p.place]
  simp only [turnMark,carry_apply]
  exact hμ a _ _

theorem Matching.reference (i : Index w) (ω : Site → A) :
    Survey.reference K (shell m G H) μ w' (p.order i) (fun z => ω z.val) =
      Survey.reference K (shell m G H) μ w i (fun z => ω z.val) := by
  change μ 0 (ω 0) * μ 0 (ω (Survey.axis (w'.get (p.order i)).2.1)) = _
  rw [p.place]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
