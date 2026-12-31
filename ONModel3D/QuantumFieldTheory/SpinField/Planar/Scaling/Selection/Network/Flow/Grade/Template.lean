module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Simple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The full high template keeps both averaged preimages, the original lower-period units, and the solution on the ordinary sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical NonGaussian Filter MeasureTheory
open Eliminate (Label low realize averaged)
open Equator.Rigid (normalizedKernel Measured)
open Letter.Packet.Field.Annulus.Symmetry (fixed sector fixedEigen)
open Mobius.Table (Outside)
open Mobius.Table.Power.Annular (kit)
open Coordinate (synth read dual)
open ContinuousLinearMap (adjoint)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High (realize_frames)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Height (Lift control)

variable {Q : FieldLaw 2} {Δ A P a b : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {r β j : ℕ}

structure Template (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal P))
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
    (a b A : ℝ) (β j : ℕ) (c₀ : κ → Label a b →₀ ℝ) (d₀ : κ → Outside →₀ ℝ)
    (v : ℝ) where
  frame : Frame κ
  tuning : Tuning κ
  period : frame.period = β
  long : frame.long = j
  protect : frame.protect = A
  small : b ≤ Mobius.Table.unit/2
  placement : ∀ q, 1/3 ≤ q → Slot.Placement frame q
  finer : tuning.finer ≠ 0
  ends : frame.ends = Ends.code (averaged s.system s.orthogonal e c₀)
    (averaged s.system s.orthogonal e d₀) Δ frame.ends.unit
  inner : Lift e s (averaged s.system s.orthogonal e c₀) 1
  outer : Lift e s (averaged s.system s.orthogonal e d₀) (min (1/8) (frame.ratio.val^P)⁻¹)
  paid : Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Paid (normalizedKernel Q) Δ
    (kit e (averaged s.system s.orthogonal e c₀) (averaged s.system s.orthogonal e d₀))
    frame.protect frame.ratio.val frame.cost v
  result : let c := averaged s.system s.orthogonal e c₀
           let d := averaged s.system s.orthogonal e d₀
           Model s e u y frame tuning (kit e c d) (synth e (realize e c Q Δ))
             (read e (adjoint (realize e d Q Δ))) (dual e (realize e c Q Δ) (adjoint (realize e d Q Δ)))
  gain : Gain frame result.table
  price : gain.a = v

namespace Template

variable {s : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c₀ : κ → Label a b →₀ ℝ} {d₀ : κ → Outside →₀ ℝ} {v : ℝ}
    (p : Template s e u y a b A β j c₀ d₀ v)

theorem ratio : p.frame.ratio.val = (β:ℝ)^j := by
  change p.frame.period ^ p.frame.long = _
  rw [p.period,p.long]

def book : Mark.Book κ :=
  ⟨a,b,p.small.trans (by unfold Mobius.Table.unit; norm_num),Δ,p.frame.ends.unit,
    averaged s.system s.orthogonal e c₀,averaged s.system s.orthogonal e d₀⟩

theorem book_ends : p.frame.ends = p.book.ends := p.ends

theorem room {q : ℝ} {w : Wide} (hq : 1/3 ≤ q) (hq' : q < 1/2)
    (hw : w.val ≤ 1/10) : Slot.Room p.frame q w (p.frame.ratio.val^3) :=
  ⟨p.result.valid.fit,hq',hq,hw,pow_pos p.frame.ratio.property _,le_rfl⟩

theorem weighted [Nonempty κ] : Nonempty (p.gain.Reading p.result.solution.response) :=
  p.gain.reading p.result.solution p.result.valid.fit

end Template

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
