module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Localize
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Drift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Analytic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! Continue the two plane charge identities along the common drift
of the spectators. The distinguished point and the cutoff stay
fixed. An empty-charge identity then permits any isolating cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open Construction
open WardFlux.Single (Killing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
  {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
  {τ : Fin 3 × Fin 3 → ι} {m : ℕ} {a : ι} {d : Factor ℝ} {C : Factor Tensor}

private theorem at_zero {F G : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → AnalyticAt ℝ F t) (hg : ∀ t, 0 ≤ t → AnalyticAt ℝ G t)
    (he : F =ᶠ[atTop] G) : F 0 = G 0 := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp he
  obtain ⟨t,ht⟩ := exists_gt (max 0 s)
  obtain ⟨ht₀,hts⟩ := max_lt_iff.mp ht
  have h : F =ᶠ[𝓝 t] G := by
    filter_upwards [Ioi_mem_nhds hts] with u hu
    exact hs u (le_of_lt hu)
  have ha : AnalyticOnNhd ℝ F (Set.Ici 0) := hf
  have hb : AnalyticOnNhd ℝ G (Set.Ici 0) := hg
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb isPreconnected_Ici
    (show t ∈ Set.Ici (0:ℝ) from ht₀.le) h (show 0 ∈ Set.Ici (0:ℝ) from le_rfl)

private theorem drift_zero (v : Point 2) (y : Config 2 m) : drift v y 0 = y := by
  funext i
  simp [drift]

private theorem escape (p : Point 2) {y : Config 2 m} (hp : ∀ i, y i ≠ p) :
    ∃ (v : Point 2) (ρ : ℝ) (U : Set (Point 2)), U ∈ 𝓝 p ∧
      (∀ x ∈ U, ρ < x 0) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x ∈ U, x ∉ Set.range (drift v y t)) ∧
      ∀ᶠ t in atTop, ∀ i, drift v y t i 0 < ρ := by
  obtain ⟨v,r,hr,hd,hf⟩ := exists_drift p hp
  let U := {x : Point 2 | radius (x-p) < r} ∩ {x | p 0 - 1 < x 0}
  have h₁ : Continuous (fun x : Point 2 => radius (x-p)) :=
    Geometry.continuous_radius.comp (continuous_id.sub continuous_const)
  have hU : U ∈ 𝓝 p := by
    have ho : IsOpen U := (isOpen_lt h₁ continuous_const).inter
      (isOpen_lt continuous_const (continuous_apply 0))
    refine ho.mem_nhds ⟨?_,sub_one_lt (p 0)⟩
    change radius (p-p) < r
    simpa [radius] using hr
  refine ⟨v,p 0 - 1,U,hU,fun _ hx => hx.2,?_,hf _⟩
  rintro t ht x hx ⟨i,rfl⟩
  exact (hd t ht i).not_ge (le_of_lt hx.1)

theorem PlaneZero.localZero (h : PlaneZero H τ) (hj : PointSource.Joint ν Y H) :
    LocalZero H τ := by
  intro m l y V hy hV hk p hp
  obtain ⟨v,ρ,U,hU,habove,hsep,hbelow⟩ := escape p hp
  refine ⟨U,hU,?_⟩
  intro g hg hc hs
  let F := fun s => charge H τ l (drift v y s) V g
  have ha (s : ℝ) (hs' : 0 ≤ s) : AnalyticAt ℝ F s := by
    refine analytic_charge hj l (drift_analytic v y s) ?_ hV hg hc τ
    exact fun x hx => Fin.cons_injective_iff.mpr
      ⟨hsep s hs' x (hs (tsupport_fderiv_subset ℝ hx)), drift_injective v hy s⟩
  have he : F =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [hbelow] with s hlow
    exact h l (drift_injective v hy s) hlow hV hk hg hc (fun x hx => habove x (hs hx))
  simpa only [F, drift_zero] using at_zero (G := fun _ => 0) ha (fun _ _ => analyticAt_const) he

private theorem outside_gradient {p : Point 2} {g : Point 2 → ℝ}
    (hp : g =ᶠ[𝓝 p] fun _ => 1) : p ∉ tsupport (fderiv ℝ g) := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [hp.eventuallyEq_nhds] with x hx
  rw [hx.fderiv_eq, fderiv_const_apply, Pi.zero_apply]

theorem PlaneSlot.slot (h : PlaneSlot H τ a d C) (hj : PointSource.Joint ν Y H)
    (he : Empty H τ) : Slot H τ a d C := by
  intro m l p y V g hpy hV hk hg hc h₁ h₀
  obtain ⟨hp,hy⟩ := Fin.cons_injective_iff.mp hpy
  obtain ⟨v,ρ,U,hU,habove,hsep,hbelow⟩ :=
    escape p (y := y) (fun i hi => hp ⟨i,hi⟩)
  have hmem : p ∈ U := mem_of_mem_nhds hU
  obtain ⟨u,hu,huc,hus,hup⟩ := exists_bump hU
  have hf : Flat (Fin.cons p y) g := by
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨1,h₁⟩
    | succ i => exact ⟨0,h₀ i⟩
  have hm : ∀ i : Fin (m+1), g =ᶠ[𝓝 ((Fin.cons p y : Config 2 (m+1)) i)] u := by
    intro i
    cases i using Fin.cases with
    | zero => exact h₁.trans hup.symm
    | succ i =>
      have hni : y i ∉ tsupport u := by
        intro hi
        apply hsep 0 le_rfl (y i) (hus hi)
        exact ⟨i, by rw [drift_zero]⟩
      exact (h₀ i).trans (notMem_tsupport_iff_eventuallyEq.mp hni).symm
  rw [he.congr hj (Fin.cons a l) hpy hV hk hg hc hf hu huc hm]
  let F := fun s => charge H τ (Fin.cons a l) (Fin.cons p (drift v y s)) V u
  let G := fun s => response H τ a l p (drift v y s) V (d V p) (C V p)
  have hi (s : ℝ) (hs : 0 ≤ s) : Function.Injective (Fin.cons p (drift v y s)) :=
    Fin.cons_injective_iff.mpr ⟨hsep s hs p hmem,drift_injective v hy s⟩
  have ha (s : ℝ) (hs : 0 ≤ s) : AnalyticAt ℝ F s := by
    refine analytic_charge hj (Fin.cons a l) (analytic_cons p (drift_analytic v y s))
      ?_ hV hu huc τ
    intro x hx
    refine Fin.cons_injective_iff.mpr ⟨?_,hi s hs⟩
    rintro ⟨i,hi'⟩
    cases i using Fin.cases with
    | zero =>
      have he' : p = x := hi'
      exact outside_gradient hup (he'.symm ▸ hx)
    | succ i =>
      exact hsep s hs x (hus (tsupport_fderiv_subset ℝ hx)) ⟨i,hi'⟩
  have hb (s : ℝ) (hs : 0 ≤ s) : AnalyticAt ℝ G s :=
    analytic_response hj l (drift_analytic v y s) (hi s hs) V τ a (d V p) (C V p)
  have heq : F =ᶠ[atTop] G := by
    filter_upwards [hbelow] with s hlow
    exact h l (drift_injective v hy s) hlow (habove p hmem) hV hk hu huc
      (fun x hx => habove x (hus hx)) hup
  simpa only [F,G,drift_zero] using at_zero ha hb heq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end
