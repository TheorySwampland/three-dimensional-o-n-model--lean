module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Word

/-! Choose one reserve before the final calibration precision. Every direction and every measured axis within the resulting window uses this same reserve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference

set_option maxHeartbeats 2600000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 1536

open Filter Meet Network Density.Graph
open Network.Flow (Frame Tuning Wide)
open Network.Flow.Mark (Book Space)
open QFTInfra.Foundation (Point)
open Lag.Puncture
open WordJet (Direction testNorm)
open Density.Graph.Exterior.Measured.Gram (localize)
open Selection.Reference (Expansion)
open Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)
open Real (exp)
open scoped Topology Classical

variable {κ A X : Type} [Fintype κ] [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {N : Tuning κ} {b : Book κ}
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w J : ℕ → ℝ} {o : F.Tables} {α : Wide}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)}
    {g : Filter ℕ} {drift : Family ℕ X X} {d : ℕ → X}
    {k M M' s j : ℕ} {B C D G : ℝ}

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {V : Flow.Family → ℝ} (S : F.Solvable ι N r o V)

include S in
theorem budget (b : Book κ) (he : F.ends = b.ends)
    (hf : Flow.Fit F) (hp : Flow.Slot.Placement F (1/3)) (ha : Flow.Room.Ample F N F.bound)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hF : F.Paid N F.bound)
    (hm : ∀ k, Lag.Clock.Motion g w J k R d drift) (hforward : Period.Forward g w J R drift)
    (hq : BoundedCoeff g p) (ht : Move.Translates g w d p (fun s => p (s+1)))
    (ho : Tendsto (fun s => origin (p s)) g (𝓝 (F.slice o α.width)))
    (k : ℕ) (hB : 1 ≤ B)
    (hprice : ∃ G ≥ (1:ℝ), ∀ M, ∀ᶠ D in atTop, ∀ᶠ s in g,
      let j := depth w D s
      Quoted w mark U o α R p N.apart k M s j (enlarge F N B) ∧
      Refined w mark U o α R p k M s j (enlarge F N B) G) :
    ∃ C ≥ (1:ℝ), ∃ M' : ℕ, ∀ M, ∀ᶠ D in atTop, ∀ᶠ s in g,
      Payment w F N b mark U o α R p k M M' s (depth w D s) B C := by
  have hW : Line.Words g w drift o α R p := Line.words o α hm hforward hq ht
  have hord : Shift.Gram.Ordinary g w o α R p k :=
    fun A _ h => Exterior.Measured.uniform o α hw hJ (hm 1).growth hq k A h
  obtain ⟨D,_,C,hC,M',hM⟩ := baseline S b he hf hp ha hw hJ hF ho hW k hord hB
  obtain ⟨G,_,hG⟩ := hprice
  refine ⟨max C (2*G+D),hC.trans (le_max_left ..),M',fun M => ?_⟩
  filter_upwards [hG M] with D hD
  filter_upwards [hD,hM,hw.large] with s hs hM hw'
  exact combine hf hp ha hw' hs hM

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
