module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Projection.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Projection.Descent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch

/-! Build a finite family of convergent module generators directly
from the traces. This avoids freeness or a prescribed basis on the
reduced stationary ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection

open MvPowerSeries Selection.Terminal Selection.Valuation Selection.Branch
open UniqueCFT.Rigidity.Approx (Conv)

variable {ι β γ κ σ α : Type} [Fintype ι] [Fintype β] [Fintype γ]

theorem analytic_map (f : Formal ι →ₐ[ℂ] Formal γ) (hf : IsLocalHom f)
    (hc : ∀ i, Conv (f (X i))) {x : Formal ι} (hx : Conv x) : Conv (f x) := by
  have hz (i : ι) : constantCoeff (f (X i)) = 0 := by
    by_contra hn
    have hu := isUnit_of_map_unit f _ (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn))
    rw [isUnit_iff_constantCoeff,constantCoeff_X] at hu
    exact not_isUnit_zero hu
  have hs := hasSubst_of_constantCoeff_zero hz
  let g : Formal ι →ₐ[ℂ] Formal γ := substAlgHom hs
  have hg : IsLocalHom g := by
    constructor
    intro p hp
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    intro h
    apply (hp.map constantCoeff).ne_zero
    unfold g
    rw [substAlgHom_apply]
    exact constantCoeff_subst_eq_zero hs hz h
  have he : f x = g x := by
    apply arc_ext
    intro a ha
    have hf' : IsLocalHom (a.comp f) :=
      ⟨fun q hq => isUnit_of_map_unit f q (isUnit_of_map_unit a _ hq)⟩
    have hg' : IsLocalHom (a.comp g) :=
      ⟨fun q hq => isUnit_of_map_unit g q (isUnit_of_map_unit a _ hq)⟩
    change a.comp f x = a.comp g x
    rw [arc_subst _ hf',arc_subst _ hg']
    simp only [g,AlgHom.comp_apply,substAlgHom_X]
  rw [he,show g x = subst _ x from substAlgHom_apply hs _]
  exact hx.subst hc hz

variable [Fintype κ]

theorem assemble (A : κ → Formal ι →ₐ[ℂ] Formal γ)
    (u : Formal β →ₐ[ℂ] Formal ι) (v : Formal β →ₐ[ℂ] Formal γ)
    (hl : ∀ k, IsLocalHom (A k)) (hx : ∀ k i, Conv (A k (X i)))
    (hu : IsLocalHom u) (hb : ∀ i, Conv (u (X i))) (hv : IsLocalHom v)
    (hi : Function.Injective v) (hr : ∀ p, Conv (v p) → Conv p)
    (hc : ∀ k x, A k (u x) = v x) (ht : ∀ x, ∃ p, v p = ∑ k, A k x) :
    ∃ (J : Type) (_ : Fintype J) (D : Cover ι β γ κ J), D.sheet = A ∧ Regular D := by
  obtain ⟨J,_,b,hb',he⟩ := basis_for A u v hc ht {x | Conv x}
  let D : Cover ι β γ κ J :=
    { sheet := A
      source := u
      target := v
      commutes := hc
      basis := b
      spans := fun x => closed A v hl hv b x (fun n => he _ (cut_conv n x))
      trace := ht }
  exact ⟨J,inferInstance,D,rfl,hi,hr,fun p => analytic_map u hu hb p.property,hb',
    fun k j => analytic_map (A k) (hl k) (hx k) (hb' j),hx⟩

variable [Fintype σ] {D : Cover ι β γ κ σ}
    {T : Observation ι α} {F : ι → Formal ι}

theorem Regular.probe (h : Regular D) (hl : ∀ k, IsLocalHom (D.sheet k))
    (hk : D.ideal = (stationaryIdeal F).radical)
    (hg : Growth T) (hm : MarkerAlong F T.response)
    (hf : ∀ i, constantCoeff (F i) = 0) (hz : ∀ i, T.seed (T.row i) = 0)
    (hr : ∀ z, FiniteReading F (fun a => T.lift a z)) : AnalyticProbe F := by
  choose p hp using fun z => (hr z).formal
  have hu (k : κ) (i : ι) : D.sheet k (F i) = 0 := by
    have hh : F i ∈ (stationaryIdeal F).radical :=
      Ideal.le_radical (Ideal.subset_span (Set.mem_range_self i))
    rw [← hk] at hh
    exact Ideal.mem_iInf.mp hh k
  have he : Extended (stationaryIdeal F).radical := hk ▸ h.extended
  apply T.probe hm hf hz he.reduced
  intro z
  have ha (k : κ) := hg.pullback (D.sheet k) (hl k) (hu k) (h.coordinate k) hp z
  obtain ⟨y,hy,ht,_⟩ := h.approximate 0 ha
  refine ⟨⟨y,hy⟩,fun a hlocal hs => ?_⟩
  have hq : p z - y ∈ (stationaryIdeal F).radical := by
    rw [← hk]
    apply Ideal.mem_iInf.mpr
    exact fun k => (map_sub _ _ _).trans (sub_eq_zero.mpr (ht k))
  have ham : a (p z - y) = 0 := (stationary_iff a).mp hs hq
  rw [map_sub,sub_eq_zero] at ham
  exact (hp z ⟨a,hlocal,hs⟩).symm.trans ham

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection
end
