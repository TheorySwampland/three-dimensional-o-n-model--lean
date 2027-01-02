module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Control.Both
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Applied
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Price.Access
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A single real measurement supplies all transported matrix words. Empty input is evaluated at the mass of the same reader, without choosing a fictitious tone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost

open Network Network.Flow WordJet
open Flow.Mark (Book Space)
open Reconcile.Dynamic (state dual)
open Reconcile.Endpoint (length)
open QFTInfra.Foundation (Point radius)
open Meet.Resolvent (Sequence)
open Real (exp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Frame κ} {b : Book κ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℕ → ℝ} {o : F.Tables} {u : Wide}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)}
    {L : Space Direction →ₗ[Direction] Direction} {t₀ : F.Tone}
    {s j n k M P T : ℕ} {x : X} {y z : Point 2} {d B C A ε : ℝ} {a : ℤ}

variable (h : Measure.Applied w b L o u R p s x k M t₀ ε j y d B P)
    (hP : 2*length F ≤ P) (hL : L 1 = 1) (hf : Fit F) (hw : 0 ≤ w s) (hn : k ≤ n)

include h hP hL hf hw hn

theorem recorded_at {v : Flow.Family} (hv : Control.Placed t₀ z a v B) :
    Matches F b (Gram.localize L (z,F.tone a)) k (w s^M) (Read.word o u R p s n x a) v := by
  obtain ⟨L',ha,hr⟩ := Limb.Match.relative h hL hf hw hn z a v hv
  exact ⟨fun _ => False,L',ha.reduce hP,hr⟩

theorem record (hc : Control.Covers F C) (hB : C*A ≤ B) (hA : 2 ≤ A)
    (ha : |(a:ℝ)| ≤ A) (hz : radius (z-Limb.origin t₀) ≤ exp A)
    (hT : (T:ℝ) ≤ A) :
    Recorded F b L (z,F.tone a) k T (w s^M) (Read.word o u R p s n x a) := by
  have hq := hc t₀ z A hA a ha hz
  constructor
  · intro m hm i j
    exact recorded_at h hP hL hf hw hn
      (((hq m ((Nat.cast_le.mpr hm).trans hT) i).2 j).mono hB)
  intro m hm i
  exact recorded_at h hP hL hf hw hn (((hq m ((Nat.cast_le.mpr hm.le).trans hT) i).1).mono hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost
end
