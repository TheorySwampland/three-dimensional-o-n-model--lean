module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Linearity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Conclusion

/-! Identify the physical column in arbitrary directions before applying any comparison of depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Delay

open Critical Network Filter Reference PowerSeries WordJet
open Meet.Reading (positive Hilbert)
open Meet.Resolvent (Sequence)
open Actual Potential Lag
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open scoped Classical

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Chain.Scale.Report.Gain.Carrier.Tier.Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ))))
    (U : ℤ → Reference.Expansion ℕ A X) (mark : Fin 2 → A → ℝ) (s j : ℕ)

variable {α ι : Type} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame α} {N : Flow.Tuning α} {r₀ : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B₀ : F.Solvable ι N r₀ o V) (i n : ℕ)


set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem read (b : Flow.Mark.Book α) (he : F.ends = b.ends) (x y : X) (a : ι) :
    Lag.column B.toBasis B₀ (Lag.inserted d R U mark) i j s n (fun _ => x) y a =
      ∑ c, B₀.fold (a,c)*Lag.Axis.field F b
        (fun s j u => Lag.insertMarked mark U s j u (Lag.charge d R s j)) s x y j i c n := by
  rw [Lag.measured_column]
  exact Lag.Axis.outer_eq b B₀ (Lag.inserted d R U mark) he s i j x y n a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Delay
end
