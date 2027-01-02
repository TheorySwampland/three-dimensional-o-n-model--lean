module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Cost

/-! The same report on the larger box has the same marginal charge.
Its bundle uses the original ring support, with only the containing
box enlarged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Finset TreeJet WordJet
open Meet.Reading (project)
open scoped Classical

variable {A : Type} [Fintype A] {S T : Finset Site} {D U : Set Site}
    {H M E r : ℝ} {k : ℕ} {F G : (↥S → A) → Direction}
    {Y : (↥T → A) → Direction}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℤ} {x : X}
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open PowerSeries (coeff)

variable {I : Type} [Fintype I] {m d b : ℕ}
    {K : Reference.Channel (width m) A}
    (h : S ⊆ T) (P : Kernel (↥S → A) I)

def lift : Kernel (↥T → A) I where
  prob y := P.prob (project h y)
  nonneg y := P.nonneg (project h y)
  total y := P.total (project h y)

omit [Fintype A] in
theorem lift_report (f : I → Direction) : report (lift h P) f = report P f ∘ project h := rfl

theorem lift_charge (hb : Baseline p s n) (hc : Consistent p s n) (x : X) (i : I) :
    (table hb T x).charge (lift h P) i = (table hb S x).charge P i := by
  rw [Model.charge,Model.charge,← Model.raw_zero,← Model.raw_zero]
  exact congrArg (coeff 0) (Relay.table_project hb hc h x (fun y => PowerSeries.C (P.prob y i)))

theorem lift_fare (hb : Baseline p s n) (hc : Consistent p s n) (x : X) (f : I → Direction) :
    (table hb T x).fare (lift h P) k r f = (table hb S x).fare P k r f := by
  simp only [Model.fare,lift_charge h P hb hc]

variable {P}

attribute [local instance] Entry.Bundle.finite

def lift_bundle (u : Entry.Bundle K d b D P) : Entry.Bundle K d b D (lift h P) where
  ι := u.ι
  item := u.item
  depth := u.depth
  card := u.card
  within i := (u.within i).trans h
  localize := u.localize
  separate := u.separate
  index := u.index
  product y z := u.product (project h y) z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
