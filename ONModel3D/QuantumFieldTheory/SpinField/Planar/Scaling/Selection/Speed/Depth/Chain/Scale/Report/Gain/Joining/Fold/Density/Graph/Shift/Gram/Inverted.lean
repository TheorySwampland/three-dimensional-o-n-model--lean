module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Gram.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Timed

/-! Invert the Gram operators on their common origin neighborhood. In each retained row the resulting diagonal agrees with the physical formal inverse through the requested degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram

open Filter Finset Network Meet Selection.Path Selection.Path.Series PowerSeries WordJet
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open Reconcile.Projection (rawGram raw_entry word_analytic gram_unit)
open Meet.Resolvent (Sequence)
open Move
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
    {v : Family ℕ X X} {d : ℕ → X}

local notation "Op" => (κ → ℝ) →L[ℝ] κ → ℝ
local notation "Pair" => Fin F.ends.count × Fin F.ends.count
variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (H : F.Solvable ι N r o V) (u : Wide)


theorem reference (hF : F.Paid N F.bound) :
    (fun z => (rawGram F (fun b => Read.scalar o u b z))⁻¹ʳ) =ᶠ[𝓝 (F.slice o u.width)]
      (fun z => Flow.matrix (H.twin.sampled u (F.put o u.width z))) := by
  filter_upwards [Flow.Slot.sampled_entry u H.twin rfl] with z hz
  refine Flow.matrix_ext fun i j => ?_
  rw [Flow.entry_matrix]
  exact (Reconcile.gram_form H u hF 0 (fun _ => z) i j).symm.trans (hz (i,j)).symm

theorem inverted (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hF : F.Paid N F.bound)
    (h : Track.State l w v (Track.visit w J R p) p (F.slice o u.width)) :
    ∃ (D : ℤ → Family ℕ X (Op)) (P : Family ℕ X (Op)),
      Track.Paired l w v D (fun _ => P) ∧
      Evaluates l w p (fun z => Flow.matrix (H.twin.sampled u (F.put o u.width z))) P ∧
      ∀ B : ℝ, ∀ᶠ s in l, ∀ n (x : X) (a : ℤ), |(a:ℝ)| ≤ B*window w s →
        Track.Through n (Track.matrix (D a) s x)
          (Arm.inverse (bridgeMatrix F (Read.word o u R p s n x a) 0)) := by
  have hu := gram_unit H hF
  have hi : AnalyticAt ℝ _root_.Ring.inverse (rawGram F V) := by
    obtain ⟨a,ha⟩ := hu
    exact ha ▸ analyticAt_inverse a
  obtain ⟨a,ha⟩ := hi
  obtain ⟨D,P,hD,hP,hT⟩ := assemble (u := u) H.steady hw hJ h
  obtain ⟨hI,hr⟩ := hD.inverse hw hu ha
  refine ⟨_,_,hI.paired,?_,fun B => ?_⟩
  · have hg := Reconcile.Projection.gram_analytic F (fun z b => Read.scalar o u b z)
      (F.slice o u.width) (fun b => word_analytic o u b _)
    have hb := Evaluates.field ha hD.bounded hD.base hw.zero
    have he : (fun b => Read.scalar o u b (F.slice o u.width)) = V := by
      funext b
      rw [Read.scalar,F.put_slice,H.steady u]
    refine eval_congr hw.zero h.bounded h.base ?_ (reference H u hF)
    exact hP.bind hb h.bounded h.base hw.zero hg.continuousAt (by rw [he]; exact ha.analyticAt)
  obtain ⟨_,_,ht⟩ := initial H u hw hJ hF R h.base B
  filter_upwards [hT B,ht,hr] with s hs ht hr n x j hj
  exact (hs n x j hj).inverse (hr j x).2 (ht j hj n x).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram
end
