module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly.Alignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Estimate

/-! Geometric data for changing the marked sites at one observation time. Each translated site keeps its colour and reference length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Transport

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox Index)
open Network
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j B k : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ρ R : Spacing} {α : ℝ} {a a' : Signal.Mark}
    {w w' : List Signal.Mark}
    {κ : Type} {F : Network.Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t}

def Near (a a' : Signal.Mark) : Prop := a.2 = a'.2 ∧ ‖a.1-a'.1‖ ≤ 2

structure Position (K : Channel (width m) A) (g j : ℕ) (ρ : Spacing)
    (w w' : List Signal.Mark) : Prop where
  near : List.Forall₂ Near w w'
  record : Expense.Record K g j w'
  site : ∀ i : Index w', Layout.Placed m 1 j (Layout.diameter ρ (w'.get i)) (w'.get i).1
  space : ∀ i : Index w', ‖(w'.get i).1‖ + ((w'.get i).2.1:ℝ) + 2*(width m:ℝ) ≤
    Layout.smallBox m j
  large : ∀ i : Index w', exp (Real.log (width m)/2*(j:ℝ)) ≤ Layout.diameter ρ (w'.get i)
  gap : ∀ i l : Index w', i ≠ l →
    ((Layout.diameter ρ (w'.get i):ℝ) + Layout.diameter ρ (w'.get l))/2 <
      ‖(w'.get i).1-(w'.get l).1‖

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Transport
end
