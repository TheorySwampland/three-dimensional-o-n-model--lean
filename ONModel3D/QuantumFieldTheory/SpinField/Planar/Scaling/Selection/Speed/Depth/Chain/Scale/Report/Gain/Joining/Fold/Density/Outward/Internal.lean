module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Domain.Budget

/-! Enlarge the spatial support without changing the negative level or the direction of the calibrated row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Outward

open Critical Filter Finset Real Reference TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {β : Group3 →* Equiv.Perm A}
    {l : Filter ℕ} {T : ℕ → ℕ}

theorem internal (h : Expense.Internal l T β U) (C B k : ℕ) :
    ∀ᶠ a in late l T, ∀ hb : Baseline U a.1 (-(a.2:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
      ∀ S ⊆ box ⌈exp (B*((C*a.2:ℕ):ℝ))⌉₊, ∀ g : Group3, g.1 = 1 →
      Expense.Invariant (table hb S x) k (Expense.action β S g) := by
  filter_upwards [later_iff.mpr (h.finite k (Lag.Endcap.Domain.budget B C))] with a ha hb x hx S hS g hg
  exact Expense.invariant_table x hb (ha S (hS.trans (Lag.Endcap.Domain.window ..)) g hg x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Outward
end
