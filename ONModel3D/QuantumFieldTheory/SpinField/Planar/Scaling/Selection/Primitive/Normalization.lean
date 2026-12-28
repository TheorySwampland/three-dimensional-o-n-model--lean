module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Normalization.Branch

/-! Recover the transverse analytic test by treating each minimal
prime separately. The parameter dimensions, ramification and number
of sheets need not agree on the different components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Normalization

open MvPowerSeries Selection.Terminal Selection.Valuation Selection.Branch
open Selection.Projection (Formal)
open UniqueCFT.Rigidity.Approx (convergent)

variable {ι α : Type} [Fintype ι] {T : Observation ι α}
    {F : ι → Formal ι} {p : α → Formal ι}

theorem on_branch {P : Ideal (Formal ι)} [P.IsPrime] (hP : stationaryIdeal F ≤ P)
    {β : Type} [Fintype β] {u : Formal β →ₐ[ℂ] Formal ι}
    (hb : FiniteBase P u) (hs : Splits P u) (hg : Growth T)
    (hp : ∀ z, ∀ a : Stationary F, a.val (p z) = T.lift a.val z) :
    Extended P ∧ ∀ z, ∃ y : convergent ι, p z - inclusion ι y ∈ P := by
  obtain ⟨γ,κ,J,_,_,_,D,hD,hr⟩ := hs.cover hb
  have hu (k : κ) (i : ι) : D.sheet k (F i) = 0 := by
    have hm : F i ∈ P := hP (Ideal.subset_span (Set.mem_range_self i))
    rw [← hD] at hm
    exact Ideal.mem_iInf.mp hm k
  refine ⟨hD ▸ hr.extended,fun z => ?_⟩
  have hc (k : κ) := hg.pullback (D.sheet k) (local_formal _) (hu k) (hr.coordinate k) hp z
  obtain ⟨y,hy,he,_⟩ := hr.approximate 0 hc
  refine ⟨⟨y,hy⟩,?_⟩
  rw [← hD]
  exact Ideal.mem_iInf.mpr fun k => (map_sub _ _ _).trans (sub_eq_zero.mpr (he k))

theorem probe (hg : Growth T) (hm : MarkerAlong F T.response)
    (hf : ∀ i, constantCoeff (F i) = 0) (hz : ∀ i, T.seed (T.row i) = 0)
    (hr : ∀ z, FiniteReading F (fun a => T.lift a z))
    (hs : ∀ P ∈ (stationaryIdeal F).minimalPrimes,
      ∃ (β : Type) (_ : Fintype β) (u : Formal β →ₐ[ℂ] Formal ι), FiniteBase P u ∧ Splits P u) :
    AnalyticProbe F := by
  classical
  choose p hp using fun z => (hr z).formal
  let S := (stationaryIdeal F).minimalPrimes
  have : Finite S := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).to_subtype
  have he (P : S) : Extended P.val ∧
      ∀ z, ∃ y : convergent ι, p z - inclusion ι y ∈ P.val := by
    obtain ⟨β,_,u,hb,hu⟩ := hs P.val P.property
    have := P.property.isPrime
    exact on_branch P.property.le hb hu hg hp
  have hd := of_minimal (F := F) fun P hP => (he ⟨P,hP⟩).1
  apply T.probe hm hf hz hd.reduced
  intro z
  let I (P : S) := P.val.comap (inclusion ι)
  choose f h using fun P => (he P).2 z
  obtain ⟨y,hy⟩ := Branch.glue I f (x := p z) (fun P => (he P).1.ge (h P))
  have hc : p z - inclusion ι y ∈ (stationaryIdeal F).radical := by
    rw [← Ideal.sInf_minimalPrimes,Ideal.mem_sInf]
    exact fun P hP => (he ⟨P,hP⟩).1.le (Ideal.mem_iInf.mp hy ⟨P,hP⟩)
  refine ⟨y,fun a ha hF => ?_⟩
  have hx : a (p z - inclusion ι y) = 0 := (stationary_iff a).mp hF hc
  rw [map_sub,sub_eq_zero] at hx
  exact (hp z ⟨a,ha,hF⟩).symm.trans hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Normalization
end
