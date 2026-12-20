module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.UniqueVisit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Project
import Mathlib.MeasureTheory.Measure.Continuity

/-! A connection inside a fixed region can be read from the pairings
there and the bonds meeting the region. Enlarge that region only after
passing to the infinite-volume network law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {ω ω' : Network} {R S : Finset Site} {x y : Site}

theorem SegmentIn.transfer (h : SegmentIn ω R x y)
    (he : ∀ e ∈ incidentBonds R, ω.1 e = ω'.1 e) (hv : ∀ z ∈ R, ω.2 z = ω'.2 z) :
    SegmentIn ω' R x y := by
  obtain ⟨p,n,hn,hx,hy,hp,hi⟩ := h
  have ht (i : ℕ) (h : i ≤ n) : (successor ω')^[i] p = (successor ω)^[i] p := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hm := (hp _ h).1
      rw [Function.iterate_succ_apply'] at hm
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
      change (cross ((successor ω)^[i] p)).1 ∈ R at hm
      generalize (successor ω)^[i] p = q at hm ⊢
      unfold successor pairAddress
      rw [hv _ hm]
  refine ⟨p,n,hn,hx,by rw [ht n le_rfl,hy],?_,?_⟩
  · intro i h
    rw [ht i h]
    have hm := (hp i h).1
    have hs := siteTape_congr _ (u := ω.1) (v := ω'.1)
      (fun e he' => he e (incident_mono (Finset.singleton_subset_iff.mpr hm) he'))
    refine ⟨hm,?_⟩
    rw [IsAt,← hs]
    exact (hp i h).2
  · intro i h hn'
    rw [ht i hn'.le]
    exact hi i h hn'

theorem connectedIn_congr (he : ∀ e ∈ incidentBonds R, ω.1 e = ω'.1 e)
    (hv : ∀ z ∈ R, ω.2 z = ω'.2 z) :
    ConnectedIn ω R x y ↔ ConnectedIn ω' R x y := by
  have he' := fun e he₀ => (he e he₀).symm
  have hv' := fun z hz => (hv z hz).symm
  exact or_congr ⟨fun h => h.transfer he hv,fun h => h.transfer he' hv'⟩
    ⟨fun h => h.transfer he hv,fun h => h.transfer he' hv'⟩

theorem measurableSet_connectedIn (R : Finset Site) (x y : Site) :
    MeasurableSet {ω | ConnectedIn ω R x y} := by
  let s := {ω | ConnectedIn ω R x y}
  have he : cut R R ⁻¹' (cut R R '' s) = s := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro ω' ⟨ω,hω,h⟩
    exact (connectedIn_congr (R := R) (ω := ω) (ω' := ω')
      (fun e he => congrFun (congrArg Prod.fst h) ⟨e,he⟩)
      (fun z hz => congrFun (congrArg Prod.snd h) ⟨z,hz⟩)).mp hω
  rw [← show cut R R ⁻¹' (cut R R '' s) = {ω | ConnectedIn ω R x y} from he]
  exact measurable_cut R R (Set.to_countable _).measurableSet

variable {β : ℝ}

theorem tendsto_networkVolume_connectedIn (hβ : 0 ≤ β) (R : Finset Site) (x y : Site)
    {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}
    (hΩ : ∀ U : Finset Site, ∀ᶠ i in l, U ⊆ Ω i) :
    Tendsto (fun i => (networkVolume hβ (Ω i)).toMeasure.real {ω | ConnectedIn ω R x y}) l
      (𝓝 ((networkLaw hβ).toMeasure.real {ω | ConnectedIn ω R x y})) :=
  tendsto_network_event hβ (incidentBonds R) R _ (fun _ _ he hv => connectedIn_congr he hv) hΩ

theorem tendsto_networkLaw_connectedIn (hβ : 0 ≤ β) (hxy : x ≠ y) :
    Tendsto (fun R : Finset Site => (networkLaw hβ).toMeasure.real {ω | ConnectedIn ω R x y})
      atTop (𝓝 ((networkLaw hβ).toMeasure.real {ω | Connected ω x y})) := by
  let s := fun R : Finset Site => {ω | ConnectedIn ω R x y}
  have hm : Monotone s := fun _ _ h _ hω => ConnectedIn.mono hω h
  have he : (⋃ R, s R) =ᵐ[(networkLaw hβ).toMeasure] {ω | Connected ω x y} := by
    filter_upwards [networkLaw_valid hβ] with ω hω
    rw [Set.mem_iUnion]
    exact (connected_iff_exists_connectedIn hω hxy).symm
  have ht := tendsto_measure_iUnion_atTop (μ := (networkLaw hβ).toMeasure) hm
  rw [measure_congr he] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
