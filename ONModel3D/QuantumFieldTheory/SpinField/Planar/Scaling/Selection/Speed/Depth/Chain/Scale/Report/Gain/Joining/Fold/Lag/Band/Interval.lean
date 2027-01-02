module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Demand

/-! Use the measured late filter directly with pair-indexed conclusions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band

open Filter Finset TreeJet

theorem interval {l : Filter ℕ} {T : ℕ → ℕ} {p : ℕ × ℕ → Prop} :
    (∀ᶠ z in late l T, p z) ↔ ∃ D, ∀ᶠ s in l, ∀ j ∈ Icc D (T s), p (s,j) :=
  later_iff (f := fun s j => p (s,j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end
