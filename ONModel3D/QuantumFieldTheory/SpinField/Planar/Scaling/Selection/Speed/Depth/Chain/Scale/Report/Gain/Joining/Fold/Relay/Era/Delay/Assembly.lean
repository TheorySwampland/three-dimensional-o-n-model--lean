module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Delay.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Delay.Record

/-! Assemble a finite delayed renewal record from the two measured conclusions on exactly the same exterior rows. -/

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
    (U : ℤ → Reference.Expansion ℕ A X) (mark : Fin 2 → A → ℝ) {s : ℕ}

variable {α ι : Type} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame α} {N : Flow.Tuning α} {r₀ : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B₀ : F.Solvable ι N r₀ o V)


set_option maxHeartbeats 1200000
set_option maxRecDepth 4096


open Meet (depth)
open Selection.Path.Series (Family)

variable {b : Flow.Mark.Book α} {Ω : Type} [Fintype Ω] {S₀ : System Ω α}
    {w₀ : ℕ → ℝ} {n k d₀ m₀ D₀ M : ℕ} {x y : X}
    {ρ σ B₁ R₁ : ℝ} {X₀ : Ω → Direction}
    (u : Flow.Wide) (P : Family ℕ X (Table.Map F.Tone))

local notation "Y₁" => Lag.Axis.field F b
  (fun s j w => Lag.insertMarked mark U s j w (Lag.charge d R s j)) s x y
local notation "j₁" => depth w₀ D₀ s

theorem assemble (he : F.ends = b.ends) (hn : Lag.Band.Cut F d₀ j₁ 0 n)
    (hc : Compared S₀ B₁ R₁ X₀ n j₁ k F Y₁)
    (ha : ∀ i, Estimate S₀ B₁ R₁ (S₀.outside n i) X₀ n k ρ (Real.exp (4*σ*j₁)))
    (ht : Timed B₀ u R P w₀ m₀ s k M x S₀ B₁ n) :
    Recorded B₀ u R P w₀ (Lag.column B.toBasis B₀ (Lag.inserted d R U mark))
      ρ σ m₀ D₀ d₀ k M s x y :=
  ⟨n,hn,Ω,inferInstance,S₀,B₁,R₁,X₀,Y₁,hc,
    fun i q a => read d R U mark s j₁ B₀ i q b he x y a,ha,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Delay
end
