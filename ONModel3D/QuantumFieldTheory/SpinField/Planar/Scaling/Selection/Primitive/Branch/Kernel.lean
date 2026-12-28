module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Trace

/-! Passage from branchwise analytic observations to the whole reduced
stationary set. The kernel and strong injectivity conclusions of a rank
theorem are stated separately for each parametrization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch

open Selection.Terminal Selection.Valuation
open UniqueCFT.Rigidity.Approx (convergent Conv)

variable {ι κ : Type} [Fintype ι] [Finite κ] {F : ι → MvPowerSeries ι ℂ}
    {f : Arc ι → Series}

/-- Strong injectivity in the presence of a kernel. -/
def Strong {β : Type} (A : MvPowerSeries ι ℂ →ₐ[ℂ] MvPowerSeries β ℂ) : Prop :=
  ∀ x, Conv (A x) → ∃ y : convergent ι, A x = A (inclusion ι y)

variable {β : κ → Type} [∀ i, Fintype (β i)]
    (A : ∀ i, MvPowerSeries ι ℂ →ₐ[ℂ] MvPowerSeries (β i) ℂ)

theorem FiniteReading.analytic (h : FiniteReading F f)
    (hl : ∀ i, IsLocalHom (A i))
    (hk : (⨅ i, RingHom.ker (A i)) = (stationaryIdeal F).radical)
    (he : ∀ i, Extended (RingHom.ker (A i))) (hs : ∀ i, Strong (A i))
    (hu : ∀ i, ∃ u : convergent (β i), ∀ b : Arc (β i), IsLocalHom b →
      f (b.comp (A i)) = b (inclusion (β i) u)) :
    ∃ p : convergent ι, ∀ a : Arc ι, IsLocalHom a → (∀ i, a (F i) = 0) →
      f a = a (inclusion ι p) := by
  classical
  obtain ⟨x,hx⟩ := h.formal
  have hf (i : κ) (j : ι) : A i (F j) = 0 := by
    have hm : F j ∈ (stationaryIdeal F).radical :=
      Ideal.le_radical (Ideal.subset_span (Set.mem_range_self j))
    rw [← hk] at hm
    exact Ideal.mem_iInf.mp hm i
  let I (i : κ) := (RingHom.ker (A i)).comap (inclusion ι)
  have ha (i : κ) : ∃ y : convergent ι, x - inclusion ι y ∈ (I i).map (inclusion ι) := by
    obtain ⟨u,hb⟩ := hu i
    have hc : A i x = inclusion (β i) u := pullback (A i) (hl i) (hf i) hx hb
    obtain ⟨y,hy⟩ := hs i x (hc.symm ▸ (show Conv (inclusion (β i) u) from u.property))
    exact ⟨y,(he i).ge (show x - inclusion ι y ∈ RingHom.ker (A i) from
      (map_sub _ _ _).trans (sub_eq_zero.mpr hy))⟩
  choose p hp using ha
  obtain ⟨y,hy⟩ := glue I p hp
  have hm : x - inclusion ι y ∈ (stationaryIdeal F).radical := by
    rw [← hk]
    exact Ideal.mem_iInf.mpr fun i => (he i).le (Ideal.mem_iInf.mp hy i)
  refine ⟨y,fun a hlocal hzero => ?_⟩
  have hz : a (x - inclusion ι y) = 0 := (stationary_iff a).mp hzero hm
  rw [map_sub,sub_eq_zero] at hz
  exact (hx ⟨a,hlocal,hzero⟩).symm.trans hz

theorem probe {α : Type} (T : Observation ι α)
    (hm : MarkerAlong F T.response)
    (hf : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hz : ∀ i, T.seed (T.row i) = 0) (hr : ∀ z, FiniteReading F (fun a => T.lift a z))
    (hl : ∀ i, IsLocalHom (A i))
    (hk : (⨅ i, RingHom.ker (A i)) = (stationaryIdeal F).radical)
    (he : ∀ i, Extended (RingHom.ker (A i))) (hs : ∀ i, Strong (A i))
    (hu : ∀ z i, ∃ u : convergent (β i), ∀ b : Arc (β i), IsLocalHom b →
      T.lift (b.comp (A i)) z = b (inclusion (β i) u)) : AnalyticProbe F := by
  have hc : Extended (stationaryIdeal F).radical := hk ▸ Extended.intersection he
  exact T.probe hm hf hz hc.reduced fun z => (hr z).analytic A hl hk he hs (hu z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch
end
