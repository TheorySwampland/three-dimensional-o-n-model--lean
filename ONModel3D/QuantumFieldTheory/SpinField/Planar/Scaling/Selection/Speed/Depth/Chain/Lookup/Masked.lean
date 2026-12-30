module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.History.Repeated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.History

/-! The physical report for an arbitrary terminal table. The ideal
reader at a restart stays fixed across the entire chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

open Critical MeasureTheory NonGaussian Stress
open Recovery.Letter Recovery.Layer.Band Recovery.Layer.Match
open Recovery.Letter.Restart Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [MeasurableSpace A]
    {q r : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain} {ε d : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (P : ℕ → Prop) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z : ℝ)
    (D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)) (L n : ℕ)

def masked :=
  report P (interior ψ f g m z D) (Tagged.tight h freq hψ) hS (boxUnit hν) L n

theorem masked_repeated :
    Repeated (radius m L n) (masked hν hS h hψ P freq g m z D L n).read := by
  have hi (s : ℕ) := Recovery.Letter.Restart.ideal ν ψ f R h.continuous e freq s
  induction n with
  | zero =>
    simpa only [masked,report,Tagged.original hν hS h hψ freq,radius] using hi L
  | succ n ih =>
    by_cases hn : P n
    · simp only [masked,report,hn,↓reduceIte]
      exact ih.iterate (K := Meet.Terminal.rule (interior ψ f g m z D)) (fun _ => rfl) 0
    simpa only [masked,report,hn,↓reduceIte,Tagged.original hν hS h hψ freq] using hi _

theorem masked_continuous :
    ∀ i a, Continuous fun σ => ((masked hν hS h hψ P freq g m z D L n).read σ i).mass a := by
  unfold masked
  refine Gain.report_continuous P _ _ hS (boxUnit hν) L ?_ n
  intro l
  rw [Tagged.original hν hS h hψ freq]
  exact Gain.stair_continuous ν l (Tag.menu ψ f) Prod.snd _
    (Tag.channel_continuous e R freq h.continuous)
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
