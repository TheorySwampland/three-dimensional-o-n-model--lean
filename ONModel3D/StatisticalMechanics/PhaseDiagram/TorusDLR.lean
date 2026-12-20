module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Split
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence

/-! The periodic law satisfies the original resampling identity whenever
the quotient has no collisions on the neighborhood and the test support.
In particular, it need not be injective on the full lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {T : Type} [AddCommGroup T] {p : Site →+ T}
  {Λ S : Finset Site}

def patchEmbedding (p : Site →+ T) (Λ : Finset Site)
    (h : Set.InjOn p (Λ : Set Site)) : ↥Λ ↪ T :=
  ⟨fun i => p i.val,fun i j he => Subtype.ext (h i.property j.property he)⟩

theorem extend_overwrite {D : Finset Site} (hd : Λ ⊆ D)
    (hp : Set.InjOn p (D : Set Site)) (σ : T → Spin N) (η : Pattern N Λ)
    (x : Site) (hx : x ∈ D) :
    extendPeriod p (overwrite (patchEmbedding p Λ (hp.mono hd)) σ η) x =
      fillRegion Λ (extendPeriod p σ) η x := by
  by_cases h : x ∈ Λ
  · rw [fillRegion,dite_eq_left h]
    exact overwrite_at (patchEmbedding p Λ (hp.mono hd)) σ η ⟨x,h⟩
  · rw [fillRegion,dite_eq_right h]
    apply overwrite_outside
    rintro ⟨i,he⟩
    exact h ((hp (hd i.property) hx he) ▸ i.property)

def torusEdge (p : Site →+ T) (e : Site × Fin 3) : T × Fin 3 := (p e.1,e.2)

def torusTarget (p : Site →+ T) (e : T × Fin 3) : T := e.1 + p (Pi.single e.2 1)

theorem torusEdge_injOn (hp : Set.InjOn p (neighborhood Λ : Set Site)) :
    Set.InjOn (torusEdge p) (incidentBonds Λ : Set (Site × Fin 3)) := by
  intro e he f hf heq
  exact Prod.ext (hp (endpoints_mem he).1 (endpoints_mem hf).1 (congrArg Prod.fst heq))
    (congrArg (fun v : T × Fin 3 => v.2) heq)

theorem torusEdge_outside [DecidableEq T] (hp : Set.InjOn p (Λ : Set Site)) {e : T × Fin 3}
    (he : e ∉ (incidentBonds Λ).image (torusEdge p)) :
    e.1 ∉ Set.range (patchEmbedding p Λ hp) ∧
      torusTarget p e ∉ Set.range (patchEmbedding p Λ hp) := by
  constructor
  · rintro ⟨i,hi⟩
    apply he
    exact Finset.mem_image.mpr ⟨(i.val,e.2),mem_incident.mpr (.inl i.property),Prod.ext hi rfl⟩
  · rintro ⟨i,hi⟩
    apply he
    refine Finset.mem_image.mpr ⟨(i.val - Pi.single e.2 1,e.2),mem_incident.mpr (.inr ?_),?_⟩
    · simp [target]
    · change p i.val = e.1 + p (Pi.single e.2 1) at hi
      exact Prod.ext (by simp [torusEdge,hi]) rfl

variable [Fintype T]

theorem factor_torusWeight (β : ℝ) (hp : Set.InjOn p (neighborhood Λ : Set Site))
    (σ : PeriodicConfig N T) :
    ∃ c : ℝ, ∀ η : Pattern N Λ,
      torusWeight β p (overwrite (patchEmbedding p Λ (hp.mono (subset_neighborhood Λ))) σ η) =
        weight β Λ (fun x => (extendPeriod p σ x).val) η * c := by
  classical
  let j := patchEmbedding p Λ (hp.mono (subset_neighborhood Λ))
  let B := (incidentBonds Λ).image (torusEdge p)
  let f := fun ρ : PeriodicConfig N T => fun e : T × Fin 3 =>
    ⟪(ρ e.1).val,(ρ (torusTarget p e)).val⟫_ℝ
  refine ⟨Real.exp (β * ∑ e ∈ Finset.univ \ B, f σ e),fun η => ?_⟩
  let ρ := overwrite j σ η
  have he : torusEnergy p ρ = ∑ e : T × Fin 3, f ρ e :=
    (Fintype.sum_prod_type (f ρ)).symm
  rw [torusWeight,he,weight_fill,← Real.exp_add,← mul_add]
  apply congrArg (fun z : ℝ => Real.exp (β*z))
  rw [← Finset.sum_sdiff (Finset.subset_univ B), add_comm]
  congr 1
  · rw [show B = (incidentBonds Λ).image (torusEdge p) from rfl,
      Finset.sum_image (torusEdge_injOn hp)]
    apply Finset.sum_congr rfl
    intro e hm
    obtain ⟨ha,hb⟩ := endpoints_mem hm
    have hh (x) (hx : x ∈ neighborhood Λ) : ρ (p x) = fillRegion Λ (extendPeriod p σ) η x :=
      extend_overwrite (subset_neighborhood Λ) hp σ η x hx
    have he' : torusTarget p (torusEdge p e) = p (target e) := by
      simp [torusTarget,torusEdge,target]
    dsimp only [f]
    rw [he',hh _ hb]
    change ⟪(ρ (p e.1)).val,_⟫_ℝ = _
    rw [hh _ ha]
    rfl
  · apply Finset.sum_congr rfl
    intro e hm
    obtain ⟨ha,hb⟩ := torusEdge_outside (hp.mono (subset_neighborhood Λ))
      (Finset.mem_sdiff.mp hm).2
    dsimp only [f,ρ,j]
    rw [overwrite_outside _ _ _ ha,overwrite_outside _ _ _ hb]
omit [Fintype T] in
theorem overwrite_local_identity (β : ℝ) (hp : Set.InjOn p (↑(neighborhood Λ ∪ S) : Set Site))
    (F : C(Pattern N S,ℝ)) (σ : PeriodicConfig N T) (η : Pattern N Λ) :
    let j := patchEmbedding p Λ (hp.mono ((subset_neighborhood Λ).trans Finset.subset_union_left))
    let τ := extendPeriod p (overwrite j σ η)
    observe F τ - resample β Λ (observe F) τ =
      observe F (fillRegion Λ (extendPeriod p σ) η) -
        resample β Λ (observe F) (fillRegion Λ (extendPeriod p σ) η) := by
  intro j τ
  let ρ := fillRegion Λ (extendPeriod p σ) η
  have he (x) (hx : x ∈ neighborhood Λ ∪ S) : τ x = ρ x :=
    extend_overwrite ((subset_neighborhood Λ).trans Finset.subset_union_left) hp σ η x hx
  have hs (x) (hx : x ∈ S) := he x (Finset.mem_union_right _ hx)
  have hn (x) (hx : x ∈ neighborhood Λ) := he x (Finset.mem_union_left _ hx)
  have ho : observe F τ = observe F ρ := congrArg F (funext fun i => hs i.val i.property)
  have hf (ξ : Pattern N Λ) : observe F (fillRegion Λ τ ξ) = observe F (fillRegion Λ ρ ξ) := by
    apply congrArg F
    funext i
    by_cases hi : i.val ∈ Λ <;> simp [fillRegion,hi,hs i.val i.property]
  change observe F τ - resample β Λ (observe F) τ = observe F ρ - resample β Λ (observe F) ρ
  simp only [ho,resample,finiteExpectation,hf,weight_eq_of_neighborhood hn]

/-- The periodic extension obeys DLR for a local test in any injective chart
containing the neighborhood and all sites read by the test. -/
theorem integral_resample_torus (β : ℝ) (hp : Set.InjOn p (↑(neighborhood Λ ∪ S) : Set Site))
    (F : C(Pattern N S,ℝ)) :
    (∫ σ, observe F σ ∂(periodLaw p (torusLaw N β p)).toMeasure) =
      ∫ σ, resample β Λ (observe F) σ ∂(periodLaw p (torusLaw N β p)).toMeasure := by
  let G := fun σ => observe F σ - resample β Λ (observe F) σ
  have hg : Continuous G := (observe F).continuous.sub (continuous_resample _ _ _)
  apply sub_eq_zero.mp
  rw [← integral_sub ((observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_resample β Λ (observe F)).integrable_of_hasCompactSupport (.of_compactSpace _))]
  change (∫ σ, G σ ∂(periodLaw p (torusLaw N β p)).toMeasure) = 0
  rw [integral_periodLaw p _ hg,integral_torusLaw]
  apply div_eq_zero_iff.mpr
  left
  have hn : Set.InjOn p (neighborhood Λ : Set Site) := hp.mono Finset.subset_union_left
  let j := patchEmbedding p Λ (hn.mono (subset_neighborhood Λ))
  apply integral_spinProduct_zero_of_overwrite j
  · exact ((hg.comp (continuous_extendPeriod N p)).mul
      (continuous_torusWeight N β p)).integrable_of_hasCompactSupport (.of_compactSpace _)
  intro σ
  obtain ⟨c,hc⟩ := factor_torusWeight β hn σ
  have he (η : Pattern N Λ) :
      G (extendPeriod p (overwrite j σ η)) = G (fillRegion Λ (extendPeriod p σ) η) :=
    overwrite_local_identity β hp F σ η
  simp only [he,j,hc,← mul_assoc,integral_mul_const]
  exact mul_eq_zero_of_left (integral_centered β Λ (observe F) (extendPeriod p σ)) _


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
