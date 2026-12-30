module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Ordinary

/-! At a single real law the same marked equations give the ordinary forward system. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Letter.Period.Magnetic.Germ (WeakBound)
open Slot

variable {κ : Type} [Fintype κ]

def realRecord (l : Loop Empty κ) : Record κ ℝ where
  gram := (l.gram 0).toLinearMap
  step n := (l.step n 0).toLinearMap
  source n := l.source 0 (n+1 : ℕ)
  base := l.direct 0 0
  direct n := l.direct 0 (n+1 : ℕ)
  edge n := (l.edge n 0).toLinearMap

theorem ordinary {l : Loop Empty κ} {a : ℝ} {w : ℕ → κ → ℝ} {p : κ → ℝ}
    {v : ℕ → ℝ} {q : ℝ} (h : Split (realRecord l) a w p v q) : l.Ordinary a w p v q :=
  ⟨h.initial,h.base,h.solve,h.observe,fun i => h.vector i LinearMap.id,
    h.scalar LinearMap.id⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
