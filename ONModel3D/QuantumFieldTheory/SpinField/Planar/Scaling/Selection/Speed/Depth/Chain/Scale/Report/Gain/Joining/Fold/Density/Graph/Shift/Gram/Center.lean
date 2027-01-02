module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Gram.Around
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Diagonal
import Mathlib.Tactic.Positivity

/-! The zero-order Gram inverse is uniformly bounded at all logarithmically moving origins. The matrix jet is taken only after each template has chosen its actual time. -/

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

open Reconcile.Projection (capture capture_inverse sample_analytic coeff_jet jet_sum jet_scale gram_analytic)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (o : F.Tables) (u : Wide)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (p : Family ℕ X (Table.Map F.Tone))

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem chart_analytic (s n : ℕ) (a : ℤ) (v : Flow.Family) :
    AnalyticAt ℝ (fun z => Read.atTime o u R p s n z a v) 0 :=
  (word_analytic o u v _).comp (sample_analytic R p s n _)

theorem capture_chart (s n : ℕ) (x : X) (a : ℤ) :
    capture (fun z => rawGram F (Read.atTime o u R p s n z a)) x =
      bridgeMatrix F (Read.word o u R p s n x a) 0 := by
  ext i j : 1
  simp only [capture,Matrix.of_apply,raw_entry,bridgeMatrix]
  let c (b : Fin F.ends.count × Fin F.ends.count) := F.ends.left i b.1 * F.ends.right j b.2
  let f (b : Fin F.ends.count × Fin F.ends.count) := fun z =>
    Read.atTime o u R p s n z a (F.bridge b.1 b.2 0)
  have h (b) : AnalyticAt ℝ (f b) 0 := chart_analytic o u R p s n a _
  change Reconcile.Projection.jet (fun z => ∑ b, c b * f b z) x =
    ∑ b, c b • Reconcile.Projection.jet (f b) x
  rw [jet_sum (F := fun b z => c b * f b z) (fun b => analyticAt_const.mul (h b))]
  exact sum_congr rfl fun _ _ => jet_scale _ (h _) x

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem chart_zero (s n : ℕ) (a : ℤ) :
    Read.atTime o u R p s n 0 a = Read.atTime o u R p s 0 0 a := by
  funext z
  rw [Read.atTime,Read.atTime,sample_origin,sample_origin]

theorem exact_inverse (s n : ℕ) (x : X) (a : ℤ)
    (hi : IsUnit (rawGram F (Read.atTime o u R p s 0 0 a))) :
    let A := bridgeMatrix F (Read.word o u R p s n x a) 0
    A * Arm.inverse A = 1 ∧
      Arm.inverse A = capture (fun z => (rawGram F (Read.atTime o u R p s n z a))⁻¹ʳ) x := by
  let A := bridgeMatrix F (Read.word o u R p s n x a) 0
  have hu := capture_inverse
    (gram_analytic F (fun z => Read.atTime o u R p s n z a) 0 (chart_analytic o u R p s n a))
    (by rw [chart_zero]; exact hi) x
  rw [capture_chart] at hu
  have he := congrArg constantCoeff.mapMatrix hu.2
  rw [map_mul,map_one,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,
    ← coeff_zero_eq_constantCoeff] at he
  have hh := Arm.inverse_spec A _ he
  exact ⟨hh,(left_inv_eq_right_inv hu.2 hh).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram
end
