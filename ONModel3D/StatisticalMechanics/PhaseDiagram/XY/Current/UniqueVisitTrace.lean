module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.UniqueVisit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Project
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentTrace

/-! Remove the pairings at the two marks. A segment in the observation
region still uses only retained pairings at its inner vertices and gives a
connection in the unoriented diagram. Its last step reads the destination
of the last bond, independently of the pairing at the terminal mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {β : ℝ} {R T Λ : Finset Site}
variable {x y : ↥Λ} {ω : Network}

theorem SegmentIn.connects (h : SegmentIn ω R x.val y.val) (hR : R ⊆ Λ) (hT : T ⊆ Λ)
    (hxy : x ≠ y) (hx : x.val ∉ T) (hy : y.val ∉ T)
    (hall : ∀ z : ↥Λ, z ≠ x → z ≠ y → z.val ∈ T)
    (hf : BoxFits hT (cut Λ T ω).1 (cut Λ T ω).2) :
    Segment.connects hT x y (Segment.size (cut Λ T ω).1) (cut Λ T ω).2 := by
  obtain ⟨p,n,hn,hstart,hend,hp,hi⟩ := h
  let tr := fun i : ℕ => (successor ω)^[i] p
  have hs (i : ℕ) : tr (i+1) = successor ω (tr i) := Function.iterate_succ_apply' _ _ _
  refine Segment.connects_of_trace hT hxy hx hy (Segment.matches_of_fits hf) tr hn
    ?_ hstart ?_ ?_
  · let z : ↥Λ := ⟨p.1,hR (hp 0 (Nat.zero_le n)).1⟩
    exact Segment.present_of_occupied (u := (cut Λ T ω).1) z (b := false) (i := p.2)
      (hp 0 (Nat.zero_le n)).2
  · change (tr n).1 = y.val at hend
    have he : tr n = successor ω (tr (n-1)) := by
      rw [← hs,Nat.sub_add_cancel hn]
    rw [he] at hend
    exact hend
  · intro i hin
    let z : ↥Λ := ⟨(tr (i+1)).1,hR (hp _ hin.le).1⟩
    have hu := hi (i+1) (Nat.succ_pos i) hin
    have hz : z.val ∈ T := hall z (fun h => hu.1 (congrArg Subtype.val h))
      (fun h => hu.2 (congrArg Subtype.val h))
    change (tr (i+1)).1 ∈ T at hz
    rw [hs] at hz ⊢
    exact (Segment.partialPair_restrict ω.2 (cross (tr i)) hz).symm

theorem ConnectedIn.connects (h : ConnectedIn ω R x.val y.val) (hR : R ⊆ Λ) (hT : T ⊆ Λ)
    (hxy : x ≠ y) (hx : x.val ∉ T) (hy : y.val ∉ T)
    (hall : ∀ z : ↥Λ, z ≠ x → z ≠ y → z.val ∈ T)
    (hf : BoxFits hT (cut Λ T ω).1 (cut Λ T ω).2) :
    Segment.connects hT x y (Segment.size (cut Λ T ω).1) (cut Λ T ω).2 := by
  rcases h with h | h
  · exact h.connects hR hT hxy hx hy hall hf
  · exact Segment.connects_symm
      (h.connects hR hT hxy.symm hy hx (fun z hzy hzx => hall z hzx hzy) hf)

theorem networkVolume_le_connects (hβ : 0 ≤ β) (hR : R ⊆ Λ) (hT : T ⊆ Λ)
    (hxy : x ≠ y) (hx : x.val ∉ T) (hy : y.val ∉ T)
    (hall : ∀ z : ↥Λ, z ≠ x → z ≠ y → z.val ∈ T) :
    (networkVolume hβ Λ).toMeasure.real {ω | ConnectedIn ω R x.val y.val} ≤
      (decoratedLaw hβ Λ T hT).toMeasure.real {p | Segment.connects hT x y (Segment.size p.1) p.2} := by
  have hc : MeasurePreserving (cut Λ T) (networkVolume hβ Λ).toMeasure
      (decoratedLaw hβ Λ T hT).toMeasure := ⟨measurable_cut Λ T,networkVolume_cut hβ hT⟩
  rw [← networkVolume_event hβ hT,measureReal_def,measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hc.quasiMeasurePreserving.ae (decoratedLaw_support hβ hT)] with ω hω
  exact fun h => ConnectedIn.connects h hR hT hxy hx hy hall hω.2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
