module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Masked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Shift

/-! The conditional rows remain translated copies at every update and restart. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical MeasureTheory NonGaussian Stress
open Recovery.Letter Recovery.Layer.Band Recovery.Layer.Match
open Recovery.Letter.Restart Meet.Restart
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain} {ε d : ℝ}

theorem masked_repeated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (P : ℕ → Prop) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ) (L n : ℕ) :
    Repeated (radius m L n) (masked hν hS h hψ P freq g m z t L n).read := by
  have hi (s : ℕ) := Recovery.Letter.Restart.ideal ν ψ f R h.continuous e freq s
  induction n with
  | zero =>
    simpa only [masked,report,Tagged.original hν hS h hψ freq,radius] using hi L
  | succ n ih =>
    by_cases hn : P n
    · simp only [masked,report,hn,↓reduceIte]
      exact ih.iterate (K := Meet.Terminal.rule Tagged.Omit.interior) (fun _ => rfl) 0
    simpa only [masked,report,hn,↓reduceIte,Tagged.original hν hS h hψ freq] using hi _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end
