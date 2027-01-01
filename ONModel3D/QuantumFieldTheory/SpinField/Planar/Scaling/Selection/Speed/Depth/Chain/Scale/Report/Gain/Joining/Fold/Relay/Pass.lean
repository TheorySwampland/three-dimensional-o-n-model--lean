module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Panel

/-! Expose the two physical estimates used to move from one report to the next. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite

variable {P T : Panel (↥V → A)} {f : P.I → Direction}

structure Pass (S : System (↥V → A) κ) (d : Fee κ) (j : ℕ)
    (P T : Panel (↥V → A)) where
  G : κ → κ → ℝ
  L : κ → Menu (↥V → A)
  R : κ → Menu (↥V → A)
  measured : S.Measured j T.kernel P.kernel d.k d.r d.u.δ d.u.γ
    (d.u.γ*(8*d.D+1)*d.u.cap) d.η d.u.cap d.u.H P.region T.region G L R
  domination : T.charge.Domination d.u.M
  fare : ∀ f, S.law.fare P.kernel d.k d.r f ≤ d.u.M₀ * P.charge.mass d.k d.r f
  move : ∀ (f : P.I → Direction) (n : ℕ), (∀ i, testNorm d.k d.r (f i) ≤ d.B^n) →
    T.charge.mean (S.law.average T.kernel P.kernel (fun i => testNorm d.k d.r (f i))) ≤
      d.u.M₀ * P.charge.mass d.k d.r f + d.η*d.B^n

namespace Pass

variable (h : Pass S d j P T)

def output (f : P.I → Direction) :=
  Mark.output S.law T.kernel P.kernel d.k d.r d.u.δ d.u.γ
    (S.slots j) (S.wall j) (Cut.Program.word {X}) h.L f

def Contracts :=
  Scalar.Step P.charge T.charge d.q d.u.M d.defect
    (Scalar.sweep S.law T.kernel P.kernel h.G (fun i => (h.L i).real S.law T.kernel)
      (fun i => (h.R i).row S.law P.kernel))

include h

theorem linked (hf : P.Tracked S d n X f) :
    S.Connected j T.kernel P.kernel d.k n d.r d.η d.B d.u.M₀ P.region X
      P.charge T.charge f :=
  S.connect j d.scale hf (h.fare f) (h.move f n hf.bound)

theorem track (hn : n ≤ d.m) (hf : P.Tracked S d n X f) :
    T.Tracked S d (n+1) (S.step j X) (h.output (X := X) f) :=
  System.advance h.measured d.u.tuning d.small (h.linked hf)
    (d.allowance hn) d.grow d.level d.cover

end Pass

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
