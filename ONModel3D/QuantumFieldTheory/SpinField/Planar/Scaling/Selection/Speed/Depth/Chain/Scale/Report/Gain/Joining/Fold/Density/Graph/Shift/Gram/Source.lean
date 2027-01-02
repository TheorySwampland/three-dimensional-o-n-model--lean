module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Gram.Inverted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Source

/-! A full signed source for the inverse. The arbitrarily chosen discount is imposed after inversion and the comparison holds at once for every row in the logarithmic window. -/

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


theorem source (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hF : F.Paid N F.bound)
    (hm : ∀ k, Lag.Clock.Motion l w J k R d v) (hf : Period.Forward l w J R v)
    (hp : BoundedCoeff l p) (ht : Translates l w d p (fun s => p (s+1)))
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 (F.slice o u.width))) :
    Line.Source l w v p (Prod.fst : ℤ × κ × κ → ℤ) (fun _ => 1)
      (fun z b => H.twin.map (F.put o u.width z) (u,b.2))
      (fun s n x b => Arm.inverse (bridgeMatrix F (Read.word o u R p s n x b.1) 0)
        b.2.1 b.2.2) := by
  intro ξ hξ
  obtain ⟨D,P,hD,hP,he⟩ := inverted H u hw hJ hF (Track.state hm hf hp ht ho)
  obtain ⟨A,hA,ha,hb⟩ := Shift.linear (D := D) hw hξ measurable_fst
    (entries κ) hD.1 hD.2
  let L := (Shift.weigh (P := ℤ × κ × κ) measurable_fst hξ).comp (entries κ)
  refine ⟨A,_,_,hA,eval_map L hP,ha,?_,fun B => ?_⟩
  · intro z b
    unfold L
    rw [ContinuousLinearMap.comp_apply,weigh_apply,entries_apply,
      Flow.entry_matrix,mul_one]
    rfl
  filter_upwards [he B] with s hs n i hi x b ht
  refine (hb s i (fun _ => x) b).trans ?_
  rw [entries_apply,mul_one,← Track.element]
  exact congrArg (fun t => ξ^b.1.natAbs * t) (hs n x b.1 ht i hi b.2.1 b.2.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram
end
