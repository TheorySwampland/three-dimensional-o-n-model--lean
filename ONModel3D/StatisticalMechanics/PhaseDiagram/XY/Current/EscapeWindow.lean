module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStep
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Project

/-! Reaching the outside before returning to the marked site is a local
event. The pairing at the mark is not used. Only the position of the last
step is read, so the pairing at the exit is immaterial as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

variable {ω ω' : Network} {x : Site} {R S : Finset Site} {j : Index}

/-- The walk exits the region before a return to the initial site. -/
def ExitBeforeReturn (f : Address → Address) (R : Finset Site) (p : Address) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (f^[n] p).1 ∉ R ∧ ∀ i, 0 < i → i < n → (f^[i] p).1 ≠ p.1

theorem ExitBeforeReturn.transfer {f g : Address → Address} {p : Address}
    (h : ExitBeforeReturn f R p) (hpos : ∀ q, (f q).1 = (g q).1)
    (hstep : ∀ q, (f q).1 ∈ R → (f q).1 ≠ p.1 → f q = g q) :
    ExitBeforeReturn g R p := by
  classical
  obtain ⟨n,hn,hout,hr⟩ := h
  have hex : ∃ m : ℕ, 0 < m ∧ (f^[m] p).1 ∉ R := ⟨n,hn,hout⟩
  let m := Nat.find hex
  obtain ⟨hm,hout'⟩ := Nat.find_spec hex
  have hmn : m ≤ n := Nat.find_min' hex ⟨hn,hout⟩
  have he (i : ℕ) (hi : i < m) : f^[i] p = g^[i] p := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hin : (f^[i+1] p).1 ∈ R := by
        by_contra h'
        exact Nat.find_min hex hi ⟨Nat.succ_pos _,h'⟩
      have hne := hr (i+1) (Nat.succ_pos _) (hi.trans_le hmn)
      rw [Function.iterate_succ_apply'] at hin hne
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih (by omega)]
      exact hstep _ hin hne
  refine ⟨m,hm,?_,?_⟩
  · have hm' : m-1+1 = m := Nat.sub_add_cancel hm
    have eq : (f^[m] p).1 = (g^[m] p).1 := by
      rw [← hm',Function.iterate_succ_apply',Function.iterate_succ_apply',
        he (m-1) (by omega),hpos]
    rw [← eq]
    exact hout'
  · intro i hi hil
    rw [← he i hil]
    exact hr i hi (hil.trans_le hmn)

def Escapes (ω : Network) (R : Finset Site) (x : Site) (j : Index) : Prop :=
  j.2 < (siteTape x ω.1 j.1).1 ∧ ExitBeforeReturn (successor ω) R (x,j)

def FourEscapes (ω : Network) (R : Finset Site) (x : Site) : Prop :=
  ∃ j : Fin 4 ↪ Index, ∀ i, Escapes ω R x (j i)

theorem Escapes.mono (h : Escapes ω S x j) (hR : R ⊆ S) : Escapes ω R x j := by
  obtain ⟨hj,n,hn,hout,hr⟩ := h
  exact ⟨hj,n,hn,fun he => hout (hR he),hr⟩

theorem FourEscapes.mono (h : FourEscapes ω S x) (hR : R ⊆ S) : FourEscapes ω R x := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j,fun i => (hj i).mono hR⟩

theorem Escapes.transfer (h : Escapes ω R x j)
    (he : ∀ e ∈ incidentBonds {x}, ω.1 e = ω'.1 e)
    (hv : ∀ z ∈ R, z ≠ x → ω.2 z = ω'.2 z) :
    Escapes ω' R x j := by
  refine ⟨?_,h.2.transfer (fun _ => rfl) ?_⟩
  · rw [← siteTape_congr x he]
    exact h.1
  · intro q hq hn
    unfold successor pairAddress
    rw [hv (cross q).1 hq hn]

theorem fourEscapes_congr (he : ∀ e ∈ incidentBonds {x}, ω.1 e = ω'.1 e)
    (hv : ∀ z ∈ R, z ≠ x → ω.2 z = ω'.2 z) : FourEscapes ω R x ↔ FourEscapes ω' R x := by
  refine exists_congr fun j => forall_congr' fun i => ?_
  exact ⟨fun h => h.transfer he hv,fun h =>
    h.transfer (fun e h' => (he e h').symm) (fun z h' hn => (hv z h' hn).symm)⟩

theorem measurableSet_fourEscapes (R : Finset Site) (x : Site) :
    MeasurableSet {ω | FourEscapes ω R x} := by
  let s := {ω | FourEscapes ω R x}
  have he : cut {x} R ⁻¹' (cut {x} R '' s) = s := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro ω' ⟨ω,hω,h⟩
    exact (fourEscapes_congr (R := R) (x := x) (ω := ω) (ω' := ω')
      (fun e he => congrFun (congrArg Prod.fst h) ⟨e,he⟩)
      (fun z hz _ => congrFun (congrArg Prod.snd h) ⟨z,hz⟩)).mp hω
  rw [← show cut {x} R ⁻¹' (cut {x} R '' s) = {ω | FourEscapes ω R x} from he]
  exact measurable_cut {x} R (Set.to_countable _).measurableSet

theorem tendsto_networkVolume_fourEscapes {β : ℝ} (hβ : 0 ≤ β) (R : Finset Site) (x : Site)
    {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}
    (hΩ : ∀ U : Finset Site, ∀ᶠ i in l, U ⊆ Ω i) :
    Tendsto (fun i => (networkVolume hβ (Ω i)).toMeasure.real {ω | FourEscapes ω R x}) l
      (𝓝 ((networkLaw hβ).toMeasure.real {ω | FourEscapes ω R x})) :=
  tendsto_network_event hβ (incidentBonds {x}) R _
    (fun _ _ he hv => fourEscapes_congr he (fun z hz _ => hv z hz)) hΩ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
