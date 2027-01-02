module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Estimate

/-! One side of a comparison between nearby outer lists. The two
forecasts on this side are made on the same independent rings.
Only the original parent word is shared between the sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Critical Reference TreeJet WordJet Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Exchange.Cost (Rate)
open scoped Classical

variable {A : Type} [Fintype A] {S : Finset Site}
    {m j k n : ℕ} {Q : Model (↥S → A)} {U : Set Site}
    {K : Channel (width m) A} {p : Rate k} {F G : (↥S → A) → Direction}

structure Forecast (K : Channel (width m) A) (Q : Model (↥S → A)) (U : Set Site)
    (p : Rate k) (n j : ℕ) (F G : (↥S → A) → Direction) where
  I : Type
  [finite : Fintype I]
  T : Kernel (↥S → A) I
  D : Set Site
  remote : Disjoint D U
  packet : Entry.Bundle K j (j * Entry.cost 1 j) D T
  first : I → Direction
  second : I → Direction
  pair : Side Q k (p.r j) (p.s j) D T F G first second (p.M j^n) (size p n j)
    (cost p n j) (error p n j)

attribute [local instance] Forecast.finite

variable (f : Forecast K Q U p n j F G)

include f in
theorem Forecast.bounded (P : ℕ) (hn : n ≤ P) (y : ↥S → A) :
    testNorm k 1 (F y) ≤ Real.exp (((P:ℝ)*p.cap+1)*j) :=
  (Expense.restore p.positive k j _).trans
    ((mul_le_mul_of_nonneg_left (f.pair.fine.left.bound y) (Real.exp_pos _).le).trans
      (raw_price p hn j))

theorem Forecast.first_bound {P : ℕ} {σ : ℝ} (hn : n ≤ P) (hs : ((P:ℝ)+1)*p.low ≤ σ) (i : f.I) :
    testNorm k 1 (f.first i) ≤ Real.exp (σ*j) :=
  (Expense.restore p.positive k j _).trans
    ((mul_le_mul_of_nonneg_left (f.pair.first i) (Real.exp_pos _).le).trans
      (forecast_price hn hs j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
