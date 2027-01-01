module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.BulkNatural

/-! A location can be assigned to at most one previously unused
letter. The compensating kernels still share their original bulk
integration budget when that letter is selected by the input graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Acceleration.Start.Transfer
open Acceleration.Start.Local (region budget)
open Network.Volume (Space)
open scoped NNReal

variable {κ I Z : Type} {F : Frame κ} {T : Tuning κ} {X : Finset Site}
    {u r b K t : ℝ} {a θ η : Wide} {s : ℝ≥0} {w : Flow.Family}

structure Decision (I : Type) where
  pick : Finset I → Flow.Family × Space → Option I
  measurable : ∀ S i, MeasurableSet {v | pick S v = i}
  fresh : ∀ S v i, pick S v = some i → i ∉ S

namespace Decision

variable (G : Decision I)

def cell (S : Finset I) (i : Option I) := {v | G.pick S v = i}

theorem share (F : Frame κ) (T : Tuning κ) (b : ℝ) (a : Wide) (S R : Finset I)
    (w : Flow.Family) (y : Space) :
    ∑ i ∈ R, |Bulk.weight F T b a (G.cell S (some i)) w y| ≤
      |Bulk.weight F T b a Set.univ w y| := by
  have hz (i) (hi : G.pick S (w,y) ≠ some i) :
      |Bulk.weight F T b a (G.cell S (some i)) w y| = 0 := by
    have hn : (w,y) ∉ Bulk.domain F T ∩ G.cell S (some i) := fun h => hi h.2
    rw [Bulk.weight,Set.indicator_of_notMem hn,abs_zero]
  by_cases h : ∃ i ∈ R, G.pick S (w,y) = some i
  · obtain ⟨i,hi,he⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · simp only [Bulk.weight,Set.indicator,Set.mem_inter_iff,cell,Set.mem_ofPred_eq,he,
        Set.mem_univ,and_true]
      exact le_rfl
    intro j _ hn
    exact hz _ (fun hj => hn (Option.some.inj (hj.symm.trans he)))
  rw [sum_eq_zero fun i hi => hz i fun he => h ⟨i,hi,he⟩]
  exact abs_nonneg _

theorem total (hb : Bulk.Size F u r b) (T : Tuning κ) (a : Wide) (S R : Finset I)
    (w : Flow.Family) (X : Finset Site) :
    (∑ i ∈ R, ∫ y in region r X, |Bulk.weight F T b a (G.cell S (some i)) w y|) ≤
      budget F X w * Bulk.costPerUnit F T b r := by
  have hh (i : I) := (Bulk.integrable hb T a (G.measurable S (some i)) w X).abs
  unfold cell
  rw [← integral_finsetSum _ (fun i _ => hh i)]
  exact (integral_mono (integrable_finsetSum _ fun i _ => hh i)
    (Bulk.integrable hb T a MeasurableSet.univ w X).abs
    (G.share F T b a S R w)).trans (Bulk.total hb T a MeasurableSet.univ w X)

end Decision

end Activation.Route

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
