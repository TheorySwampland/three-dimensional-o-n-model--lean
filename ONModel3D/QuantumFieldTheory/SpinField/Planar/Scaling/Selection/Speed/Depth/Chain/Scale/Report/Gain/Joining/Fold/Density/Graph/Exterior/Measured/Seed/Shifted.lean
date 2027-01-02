module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Seed.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Active
import Mathlib.Tactic.Abel

/-! A registered template and the requested extra labels are read together. Recover translated scopes at the original lattice origin and the exact normalization of the reader. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Seed

open Critical Network WordJet
open Network.Flow (Frame Sphere Wide)
open Flow.Mark (Book Space)
open Selection.Path.Series (Family)
open Meet.Resolvent (Sequence)
open Relay.Era.Middle.Integral (Active Reads)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ X A : Type} [Fintype κ] [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Frame κ} {w : ℕ → ℝ} {b : Book κ} {t : F.Tone}
    {lab : Fin 2 → A → ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    {o : F.Tables} {v : Wide} {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)} {s j k M P : ℕ} {x : X}
    {ε B : ℝ} {g q : Sphere} {T₀ T : Finset Signal.Mark}
    {L : Space Direction →ₗ[Direction] Direction}

def Shifted (w : ℕ → ℝ) (b : Book κ) (t : F.Tone)
    (lab : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (o : F.Tables) (v : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (p : Family ℕ X (Table.Map F.Tone)) (s j : ℕ) (x : X)
    (k M P : ℕ) (ε B : ℝ) (g q : Sphere) (T₀ T : Finset Signal.Mark)
    (L : Space Direction →ₗ[Direction] Direction) : Prop :=
  ∃ L', L = Gram.localize L' (offset t g) ∧
    Active w b t lab U o v R p s j x k M P ε B (center t g q.1,q.2) (T₀ ∪ T) L'

variable (h : Shifted w b t lab U o v R p s j x k M P ε B g q T₀ T L)
include h

theorem Shifted.unit : L 1 = 1 := by
  obtain ⟨L',rfl,hL⟩ := h
  rw [Gram.localize_apply,map_one,hL.unit]

theorem Shifted.moved (a : ℤ) (z : Point 2) (u : Flow.Family) (t' : F.Tone)
    (hs : Measure.Scope t t' (center t g z) a u B) :
    ∃ L', Measure.Agrees (Gram.localize L (z,F.tone a)) L' (fun _ => False) P ∧
      ∀ n ≥ k, Measure.AccurateAt w b L' o v R p s n x k M a u := by
  obtain ⟨L',rfl,hL⟩ := h
  rw [composed]
  exact hL.applied.moved u t' (center t g z) a hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Seed
end
