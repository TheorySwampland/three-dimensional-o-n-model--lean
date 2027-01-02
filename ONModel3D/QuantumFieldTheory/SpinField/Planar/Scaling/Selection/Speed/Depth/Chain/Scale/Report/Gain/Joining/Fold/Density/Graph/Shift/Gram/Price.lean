module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Gram.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Gram.Initial
import Mathlib.Tactic.Positivity

/-! The moving Gram and every sufficiently accurate real approximation have the same prescribed subexponential inverse budget. The discrepancy of inverses loses at most half of the prescribed decay exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram

open Filter Finset Network Meet Selection.Path Selection.Path.Series PowerSeries WordJet
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open Reconcile.Projection (rawGram raw_entry word_analytic gram_unit sample_origin)
open Meet.Resolvent (Sequence)
open Meet.Graph (Entries)
open scoped Classical Topology _root_.Ring Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w J : ℕ → ℝ} {B : ℝ}

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (H : F.Solvable ι N r o V) (u : Wide)

open Real (exp)
open Reconcile.Projection (dual_bound)

variable {k : ℕ} {ε m : ℝ}
    (hw : PositiveScale l w) (hJ : Depth.Common l w J) (hF : F.Paid N F.bound)
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 (F.slice o u.width)))
    (h : Ordinary l w o u R p k)
include H hw hJ hF ho h

theorem estimated (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ n ≥ k, ∀ x : X, ‖x‖ ≤ 1 → ∀ a : ℤ, |(a:ℝ)| ≤ B*window w s →
      let A := bridgeMatrix F (Read.word o u R p s n x a) 0
      A * Arm.inverse A = 1 ∧ Entries (testNorm k 1) (Arm.inverse A) (exp (ε*window w s)) := by
  obtain ⟨K,hK,hi⟩ := initial H u hw hJ hF R ho B
  obtain ⟨η,hη,he⟩ := inverse_price κ hw hK k hε
  filter_upwards [hi,he,bound hw h B hη] with s hs hp hb n hn x hx a ha
  obtain ⟨hf,hd⟩ := hs a ha n x
  have hu (i j : κ) : |(0 : Matrix κ κ ℝ) i j| ≤ 1 := by simp
  have hh := (dual_bound hK (Real.exp_pos _).le (mul_eq_one_comm.mp hf) hd
    (hb n hn x hx a ha) hu).1
  exact ⟨hf,fun i j => (hh i j).trans hp⟩

theorem difference (B : ℝ) (hm : 0 < m) (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ n ≥ k, ∀ x : X, ‖x‖ ≤ 1 → ∀ a : ℤ, |(a:ℝ)| ≤ B*window w s →
      let A := bridgeMatrix F (Read.word o u R p s n x a) 0
      ∀ M : Matrix κ κ Direction, Entries (testNorm k 1) (M-A) (exp (-m*window w s)) →
        M * Arm.inverse M = 1 ∧
        Entries (testNorm k 1) (Arm.inverse M) (exp (ε*window w s)) ∧
        Entries (testNorm k 1) (Arm.inverse M - Arm.inverse A) (exp (-(m/2)*window w s)) := by
  obtain ⟨η,hη,hb⟩ := budget κ hw hm hε
  filter_upwards [hb,estimated H u hw hJ hF ho h B hη] with s hc he n hn x hx a ha
  intro A M hM
  obtain ⟨hi,hg⟩ := he n hn x hx a ha
  obtain ⟨h₁,h₂,h₃⟩ := near hi hg hM hc.1
  exact ⟨h₁,fun i j => (h₂ i j).trans hc.2.1,fun i j => (h₃ i j).trans hc.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram
end
