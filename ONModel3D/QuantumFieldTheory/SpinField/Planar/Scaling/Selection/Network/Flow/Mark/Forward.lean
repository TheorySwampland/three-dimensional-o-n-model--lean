module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Forward

/-! Sample the finite observations in the stationary quotient. The two marked recurrences become its forward system. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Letter.Period Letter.Period.Magnetic Germ Slot

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (D : ι → MvPowerSeries ι ℝ) (M : ℕ)
local notation "J" => Separated.Quotient D M

def sampleRecord (l : Loop ι κ) : Record κ J where
  gram := Grid.block D M l.gram
  step n := Grid.block D M (l.step n)
  source n := Grid.rows D M l.source (n+1 : ℕ)
  base := Grid.scalar D M l.direct 0
  direct n := Grid.scalar D M l.direct (n+1 : ℕ)
  edge n := Grid.form D M (l.edge n)

variable {D M} {l : Loop ι κ} {a : (ι → ℝ) → ℝ} {w : ℕ → κ → Separated.Quotient D M}
    {p : κ → Separated.Quotient D M} {v : ℕ → Separated.Quotient D M}
    {q : Separated.Quotient D M}

theorem forward (h : Split (sampleRecord D M l) (sample D M a) w p v q) :
    l.Forward D M a w p v q :=
  ⟨h.initial,h.base,h.solve,h.observe,h.vector,h.scalar⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
