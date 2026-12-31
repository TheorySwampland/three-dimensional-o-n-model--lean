module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Stage
import Mathlib.Tactic.Linarith

/-! Use the measured lists verbatim for the substitution program,
with the same exponent and the selected frame's leg unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Network
open Eliminate (low Label)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)

variable {Q : FieldLaw 2} {Δ A : ℝ} {R : Spacing} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {r b j : ℕ}
namespace Template

variable {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}
    (p : Template s e u y R A b j c d)

def book : Flow.Mark.Book κ :=
  ⟨R.val/32,R.val/16,by linarith only [p.small],Δ,p.frame.ends.unit,c,d⟩

theorem book_ends : p.frame.ends = p.book.ends := p.ends

theorem room {q : ℝ} {w : Flow.Wide} (hq : 1/3 ≤ q) (hq' : q < 1/2)
    (hw : w.val ≤ 1/10) : Flow.Slot.Room p.frame q w (p.frame.ratio.val^3) :=
  ⟨p.result.valid.fit,hq',hq,hw,pow_pos p.frame.ratio.property _,le_rfl⟩

theorem window {q σ : ℝ} {w : Flow.Wide} (hσ : 0 < σ) (hs : Δ + 4*σ < 3/2)
    (he : low Q Δ (Δ+4*σ) = low Q Δ Δ) (hq : 1/3 ≤ q) (hq' : q < 1/2)
    (hw : w.val ≤ 1/10) :
    Flow.Slot.Room p.frame q w (p.frame.ratio.val^(Δ+2*σ)) ∧
      Flow.Slot.SpectralWindow (Flow.Slot.table p.result) w Δ (p.frame.ratio.val^(Δ+2*σ)) :=
  Flow.Slot.stage p.result hσ hs he hq hq' hw

end Template

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
