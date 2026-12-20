module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EscapeWindow
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentEscape
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentTrace

/-! First exits of the first layer are unchanged when the unused pairing
at the marked site is restored. The equality holds sample by sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

variable {β : ℝ} {Λ T : Finset Site}

theorem escapes_cut_iff (x : ↥Λ) (hall : ∀ z : ↥Λ, z ≠ x → z.val ∈ T)
    (ω : Network) (j : Index) :
    Segment.Escapes x (Segment.size (cut Λ T ω).1) (cut Λ T ω).2 j ↔
      Escapes ω Λ x.val j := by
  let f := fun p => Segment.partialPair (cut Λ T ω).2 (cross p)
  have he (q : Address) (hq : (cross q).1 ∈ Λ) (hne : (cross q).1 ≠ x.val) :
      f q = successor ω q := by
    have hm : (cross q).1 ∈ T := hall ⟨_,hq⟩ (fun h => hne (congrArg Subtype.val h))
    exact Segment.partialPair_restrict ω.2 (cross q) hm
  change (_ ∧ ExitBeforeReturn f Λ (x.val,j)) ↔ _ ∧ ExitBeforeReturn (successor ω) Λ (x.val,j)
  exact and_congr_right fun _ => ⟨fun h => h.transfer (fun _ => rfl) he,
    fun h => h.transfer (fun _ => rfl) (fun q hq hn => (he q hq hn).symm)⟩

theorem fourEscapes_cut_iff (x : ↥Λ) (hall : ∀ z : ↥Λ, z ≠ x → z.val ∈ T)
    (ω : Network) :
    Segment.FourEscapes x (Segment.size (cut Λ T ω).1) (cut Λ T ω).2 ↔
      FourEscapes ω Λ x.val :=
  exists_congr fun j => forall_congr' fun i => escapes_cut_iff x hall ω (j i)

theorem networkVolume_fourEscapes (hβ : 0 ≤ β) (x : ↥Λ) (hT : T ⊆ Λ)
    (hall : ∀ z : ↥Λ, z ≠ x → z.val ∈ T) :
    (networkVolume hβ Λ).toMeasure.real {ω | FourEscapes ω Λ x.val} =
      (decoratedLaw hβ Λ T hT).toMeasure.real
        {p | Segment.FourEscapes x (Segment.size p.1) p.2} := by
  rw [← networkVolume_event hβ hT]
  exact congrArg _ (Set.ext fun ω => (fourEscapes_cut_iff x hall ω).symm)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
