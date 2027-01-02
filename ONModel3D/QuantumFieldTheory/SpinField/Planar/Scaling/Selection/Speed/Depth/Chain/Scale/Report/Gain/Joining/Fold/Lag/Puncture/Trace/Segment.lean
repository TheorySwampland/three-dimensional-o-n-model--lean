module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Self
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Erase

/-! One measured annulus carries its own free-box mass and color action. Comparing two radii uses the same spin law, sensor and common order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace

open Finset WordJet TreeJet
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open scoped Classical

structure Ring (A : Type) (S : Finset Site) where
  Out : Type
  finite : Fintype Out
  kernel : @Kernel (↥S → A) Out finite
  charge : @Scalar.Charge Out finite
  action : Group3 → Equiv.Perm Out
  region : Set Site

attribute [local instance] Ring.finite

variable {A : Type} [Fintype A] {S : Finset Site}

structure Segment (Q : Model (↥S → A)) (k : ℕ) (r δ η : ℝ)
    (Y T : Ring A S) (χ ω M : ℝ) : Prop where
  nested : Y.region ⊆ T.region
  outside : Located T.kernel Y.regionᶜ
  pass : Passage Q k r δ η T.region T.kernel Y.kernel
  self : Q.Accurate T.kernel Y.kernel (Expense.empty _) k r δ η
  stable : Q.Faithful T.kernel k r (Wedge.tolerance k) η
  colors : ∀ f : Fin 2 → Y.Out → Direction, Expense.Colored Y.action k f →
    Expense.Colored T.action k (fun i => Q.predict T.kernel Y.kernel k r δ (f i))
  odd : Expense.Contracts Q T.kernel Y.kernel (Y.action halfTurn) χ
  leading : ∃ H : Fin 2 → T.Out → ℝ, Mode Q T.kernel Y.kernel Y.charge Y.action H ω
  first : ∀ (f : Y.Out → Direction) (n : ℕ), Q.fare Y.kernel n r f ≤ M*Y.charge.mass n r f
  average : ∀ (f : Y.Out → Direction) (K : ℝ), 0 ≤ K → (∀ i, testNorm k r (f i) ≤ K) →
    T.charge.mean (Q.average T.kernel Y.kernel (fun i => testNorm k r (f i))) ≤
      M*Y.charge.mass k r f + η*K

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace
end
