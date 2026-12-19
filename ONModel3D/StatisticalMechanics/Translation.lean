module

public import ONModel3D.StatisticalMechanics.GibbsLimit

/-! Translation covariance of the specification and of the set of Gibbs states. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Translate configurations with the convention in `IsTranslationInvariant`. -/
def shift (a : Site) (σ : SpinConfiguration N) : SpinConfiguration N := fun x => σ (a + x)

theorem continuous_shift (a : Site) : Continuous (shift (N := N) a) :=
  continuous_pi fun x => continuous_apply (a + x)

def translate (a : Site) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    ProbabilityMeasure (SpinConfiguration N) :=
  ν.map (shift a)

theorem continuous_translate (a : Site) : Continuous (translate (N := N) a) :=
  ProbabilityMeasure.continuous_map (continuous_shift a)

theorem integral_translate (a : Site) (ν : ProbabilityMeasure (SpinConfiguration N))
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) :
    (∫ σ, F σ ∂(translate a ν).toMeasure) = ∫ σ, F (shift a σ) ∂ν.toMeasure :=
  integral_map (continuous_shift a).measurable.aemeasurable hf.aestronglyMeasurable

theorem translate_zero (ν : ProbabilityMeasure (SpinConfiguration N)) : translate 0 ν = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [translate, ProbabilityMeasure.toMeasure_map, show shift (N := N) 0 = id by
    funext σ x; simp [shift], Measure.map_id]

theorem translate_add (a b : Site) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    translate a (translate b ν) = translate (b + a) ν := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [translate, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (continuous_shift a).measurable (continuous_shift b).measurable]
  congr 1
  funext σ x
  simp only [Function.comp_apply, shift, add_assoc]

theorem translationInvariant_iff (ν : ProbabilityMeasure (SpinConfiguration N)) :
    IsTranslationInvariant ν ↔ ∀ a, translate a ν = ν := by
  constructor
  · exact fun h a => ProbabilityMeasure.toMeasure_injective (h a).map_eq
  · intro h a
    exact ⟨(continuous_shift a).measurable, congrArg ProbabilityMeasure.toMeasure (h a)⟩

theorem isClosed_translationInvariant (N : ℕ+) :
    IsClosed {ν : ProbabilityMeasure (SpinConfiguration N) | IsTranslationInvariant ν} := by
  simp only [translationInvariant_iff, Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_eq (continuous_translate a) continuous_id

/-- Move a finite test region by `a`. -/
def move (a : Site) (Λ : Finset Site) : Finset Site :=
  Λ.map (Equiv.addLeft a).toEmbedding

theorem mem_move {Λ : Finset Site} (a x : Site) : a + x ∈ move a Λ ↔ x ∈ Λ :=
  Finset.mem_map' (Equiv.addLeft a).toEmbedding

def moveIndex (a : Site) (Λ : Finset Site) : ↥Λ ≃ ↥(move a Λ) :=
  Finset.equivMap (Equiv.addLeft a).toEmbedding Λ

def movePattern (N : ℕ+) (a : Site) (Λ : Finset Site) :
    Pattern N Λ ≃ᵐ Pattern N (move a Λ) :=
  MeasurableEquiv.piCongrLeft (fun _ => Spin N) (moveIndex a Λ)

theorem movePattern_apply (a : Site) (Λ : Finset Site) (η : Pattern N Λ) (i : ↥Λ) :
    movePattern N a Λ η (moveIndex a Λ i) = η i :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Spin N) (moveIndex a Λ) η i

theorem shift_fill (a : Site) (Λ : Finset Site) (σ : SpinConfiguration N) (η : Pattern N Λ) :
    shift a (fillRegion (move a Λ) σ (movePattern N a Λ η)) =
      fillRegion Λ (shift a σ) η := by
  funext x
  by_cases hx : x ∈ Λ
  · simp only [shift, fillRegion, dite_eq_left ((mem_move a x).mpr hx), dite_eq_left hx]
    exact movePattern_apply a Λ η ⟨x,hx⟩
  · simp [shift, fillRegion, mem_move, hx]

theorem integral_movePattern (a : Site) (Λ : Finset Site) (G : Pattern N (move a Λ) → ℝ) :
    (∫ η, G (movePattern N a Λ η) ∂reference N Λ) = ∫ η, G η ∂reference N (move a Λ) := by
  have mp : MeasurePreserving (movePattern N a Λ) (reference N Λ) (reference N (move a Λ)) :=
    measurePreserving_piCongrLeft (fun _ => sphereLaw N) (moveIndex a Λ)
  exact mp.integral_comp (movePattern N a Λ).measurableEmbedding G

theorem sum_move_incident (a : Site) (Λ : Finset Site) (G : Site × Fin 3 → ℝ) :
    (∑ e ∈ incidentBonds Λ, G (a + e.1, e.2)) = ∑ e ∈ incidentBonds (move a Λ), G e := by
  have hm (x : Site) (k : Fin 3) :
      (a + x, k) ∈ incidentBonds (move a Λ) ↔ (x,k) ∈ incidentBonds Λ := by
    simp only [mem_incident, target, add_assoc, mem_move]
  apply Finset.sum_bij (fun e _ => (a + e.1, e.2))
  · exact fun e he => (hm e.1 e.2).mpr he
  · rintro ⟨x,k⟩ _ ⟨y,j⟩ _ he
    simpa using he
  · rintro ⟨x,k⟩ hx
    refine ⟨(x - a,k), (hm _ _).mp ?_, ?_⟩
    · simpa only [add_sub_cancel] using hx
    · simp
  · exact fun _ _ => rfl

theorem weight_move (β : ℝ) (a : Site) (Λ : Finset Site) (σ : SpinConfiguration N)
    (η : Pattern N Λ) :
    weight β (move a Λ) (fun x => (σ x).val) (movePattern N a Λ η) =
      weight β Λ (fun x => (shift a σ x).val) η := by
  rw [weight_fill, weight_fill, ← sum_move_incident, ← shift_fill]
  simp only [shift, add_assoc]

/-- Translate the region, the boundary and the test together. -/
theorem resample_shift (β : ℝ) (a : Site) (Λ : Finset Site) (F : C(SpinConfiguration N, ℝ))
    (σ : SpinConfiguration N) :
    resample β Λ F (shift a σ) =
      resample β (move a Λ) (F.comp ⟨_, continuous_shift a⟩) σ := by
  unfold resample finiteExpectation
  dsimp only
  rw [← integral_movePattern a Λ, ← integral_movePattern a Λ
    (weight β (move a Λ) (fun x => (σ x).val))]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, shift_fill, weight_move]

theorem gibbs_translate (hν : IsGibbsState β ν) (a : Site) :
    IsGibbsState β (translate a ν) := by
  rw [isGibbsState_iff]
  intro Λ S F
  let G : C(Pattern N (move a S), ℝ) :=
    ⟨fun η => F (fun i => η (moveIndex a S i)),
      F.continuous.comp (continuous_pi fun i => continuous_apply (moveIndex a S i))⟩
  rw [integral_translate a ν (observe F).continuous,
      integral_translate a ν (continuous_resample β Λ (observe F))]
  simp only [resample_shift]
  exact hν (move a Λ) (move a S) G

end QFTModel.ONModel3D.StatisticalMechanics
end
