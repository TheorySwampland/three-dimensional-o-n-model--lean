module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Duration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Gram.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Reading

/-! The physical old state and every short template use the same requested arm cutoff. The terminal reader remains fixed through all orders of the response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff

open Filter Network Critical WordJet
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open Network.Flow.Mark (Space Book)
open Selection.Path.Series (Family)
open Meet.Resolvent (Sequence)
open Meet (window depth PositiveScale)
open QFTInfra.Foundation (Point radius)
open PowerSeries (coeff)
open scoped Classical Topology

variable {κ X A : Type} [Fintype κ] [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {q : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w : ℕ → ℝ} {o : F.Tables} {α : Wide} {b : Book κ} {N : Tuning κ}
    {mark : Fin 2 → A → ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2048

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {r : ℕ} {H : Flow.Family → ℝ}
    {s₀ : F.Solvable ι N r o H} {U₀ : Family ℕ X (X →L[ℝ] (ι → ℝ))}

open Reconcile.Endpoint (length)
open Reconcile.Dynamic (dual state)
open Relay.Era (recent)
open Relay.Era.Middle.Integral (duration)

def Readings (l : Filter ℕ) (w : ℕ → ℝ) (s₀ : F.Solvable ι N r o H) (hf : Flow.Fit F)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (b : Book κ) (α : Wide)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (q : Family ℕ X (Table.Map F.Tone))
    (U₀ : Family ℕ X (X →L[ℝ] (ι → ℝ))) : Prop :=
  ∀ k M : ℕ, ∀ᶠ B : ℕ in atTop, ∀ᶠ b₀ : ℕ in atTop,
    ∀ M' : ℕ, ∃ C ≥ (1:ℝ), ∃ m : ℕ, ∀ᶠ D : ℕ in atTop, ∀ᶠ s in l, ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∀ a : Recovery.Reader w b o α R q s (depth w D s) k m B C x,
    (4+2*length F)*(1+length F) ≤ a.P → ∀ n ≥ k, ∀ i ≤ k,
    ∀ t : ℤ, |(t:ℝ)| ≤ (B:ℝ) * window w s → ∀ c, ∀ j < depth w B s,
    (Charge.scene F c Frame.unit j).1 ≠ 0 → ∀ z ∈ Charge.region F N c j,
      let p := Charge.hull F N c j z
      let L := Gram.localize a.L (a.z,F.tone t)
      let v := F.octave p.2.2.val
      let r := duration F (depth w b₀ s) v
      ∃ hc : Flow.Room.ClearAt F p.1 p.2,
        |Charge.sample F mark U V b a.L s (depth w D s) x y (a.z,F.tone t) i c j z -
          (p.2.2.val^3)⁻¹ * recent
            (fun l d h => coeff h (Touch.reader b L (dual b L) hf hc (Limb.current b F L p.2 l d)))
            (Phase.spread s₀ R U₀ s (t+v) x y) r i| ≤ (p.2.2.val^3)⁻¹ * w s^(M+1) ∧
        ∀ l < r, ∀ d, testNorm k 1 (Current.Insert.measuredValue s₀ b L p l d -
          Term.response s₀ α R q s n x t l d p) ≤ w s^M'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff
end
