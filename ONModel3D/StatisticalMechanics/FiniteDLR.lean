module

public import ONModel3D.StatisticalMechanics.Resampling
import Mathlib.MeasureTheory.Integral.Prod

/-! The DLR identity in a finite volume. Disjoint product coordinates split the
reference measure, and all bonds outside the resampled region factor out. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {Λ T Ω : Finset Site}

def target (e : Site × Fin 3) : Site := e.1 + Pi.single e.2 1

theorem mem_incident {e : Site × Fin 3} :
    e ∈ incidentBonds Λ ↔ e.1 ∈ Λ ∨ target e ∈ Λ := by
  rw [incidentBonds, Finset.mem_union, Finset.mem_product, Finset.mem_image]
  simp only [Finset.mem_univ, and_true, Finset.mem_product]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨⟨x,i⟩, hx, rfl⟩
    simpa [target]
  · intro h
    exact ⟨(target e, e.2), h, by simp [target]⟩

theorem incident_mono (h : Λ ⊆ Ω) : incidentBonds Λ ⊆ incidentBonds Ω := by
  intro e he
  exact mem_incident.mpr ((mem_incident.mp he).imp (fun h' => h h') (fun h' => h h'))

/-- Sites needed for evaluating the energy of `Λ`. -/
def neighborhood (Λ : Finset Site) : Finset Site :=
  Λ ∪ ((incidentBonds Λ).image Prod.fst ∪ (incidentBonds Λ).image target)

theorem subset_neighborhood (Λ : Finset Site) : Λ ⊆ neighborhood Λ :=
  Finset.subset_union_left

theorem endpoints_mem {e : Site × Fin 3} (he : e ∈ incidentBonds Λ) :
    e.1 ∈ neighborhood Λ ∧ target e ∈ neighborhood Λ :=
  ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)),
   Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))⟩

private def joinPattern (h : Disjoint T Λ) (ξ : Pattern N T) (η : Pattern N Λ) :
    Pattern N (T ∪ Λ) :=
  MeasurableEquiv.piFinsetUnion (fun _ => Spin N) h (ξ, η)

private theorem join_left (h : Disjoint T Λ) (ξ : Pattern N T) (η : Pattern N Λ)
    {x : Site} (hx : x ∈ T) (hu : x ∈ T ∪ Λ) :
    joinPattern h ξ η ⟨x, hu⟩ = ξ ⟨x, hx⟩ :=
  Equiv.piFinsetUnion_left (fun _ => Spin N) h (f := ξ) (g := η) hx hu

private theorem join_right (h : Disjoint T Λ) (ξ : Pattern N T) (η : Pattern N Λ)
    {x : Site} (hx : x ∈ Λ) (hu : x ∈ T ∪ Λ) :
    joinPattern h ξ η ⟨x, hu⟩ = η ⟨x, hx⟩ :=
  Equiv.piFinsetUnion_right (fun _ => Spin N) h (f := ξ) (g := η) hx hu

private theorem fill_join (h : Disjoint T Λ) (σ : SpinConfiguration N)
    (ξ : Pattern N T) (η : Pattern N Λ) :
    fillRegion (T ∪ Λ) σ (joinPattern h ξ η) = fillRegion Λ (fillRegion T σ ξ) η := by
  funext x
  by_cases hx : x ∈ Λ
  · have hu : x ∈ T ∪ Λ := Finset.mem_union_right _ hx
    simp only [fillRegion, dite_eq_left hu, dite_eq_left hx, join_right h ξ η hx hu]
  by_cases ht : x ∈ T
  · have hu : x ∈ T ∪ Λ := Finset.mem_union_left _ ht
    simp only [fillRegion, dite_eq_left hu, dite_eq_right hx, dite_eq_left ht, join_left h ξ η ht hu]
  · simp [fillRegion, hx, ht]

private theorem split_integral (h : Disjoint T Λ) {G : Pattern N (T ∪ Λ) → ℝ}
    (hg : Integrable G (reference N (T ∪ Λ))) :
    (∫ ζ, G ζ ∂reference N (T ∪ Λ)) =
      ∫ ξ, ∫ η, G (joinPattern h ξ η) ∂reference N Λ ∂reference N T := by
  let e := MeasurableEquiv.piFinsetUnion (fun _ => Spin N) h
  have mp : MeasurePreserving e ((reference N T).prod (reference N Λ)) (reference N (T ∪ Λ)) :=
    measurePreserving_piFinsetUnion h (fun _ => sphereLaw N)
  rw [← mp.integral_comp e.measurableEmbedding G]
  exact integral_prod (G ∘ e) (mp.integrable_comp_of_integrable hg)

private theorem factor_weight (β : ℝ) (h : Disjoint T Λ) (b : Site → SpinSpace N)
    (σ : SpinConfiguration N)
    (hb : ∀ x ∈ neighborhood Λ, x ∉ T ∪ Λ → b x = (σ x).val)
    (ξ : Pattern N T) :
    ∃ c : ℝ, ∀ η : Pattern N Λ, weight β (T ∪ Λ) b (joinPattern h ξ η) =
      weight β Λ (fun x => (fillRegion T σ ξ x).val) η * c := by
  let u := field T b ξ
  refine ⟨Real.exp (β * ∑ e ∈ incidentBonds (T ∪ Λ) \ incidentBonds Λ,
    ⟪u e.1, u (target e)⟫_ℝ), fun η => ?_⟩
  let v := field (T ∪ Λ) b (joinPattern h ξ η)
  have outside (x : Site) (hx : x ∉ Λ) : v x = u x := by
    by_cases ht : x ∈ T
    · have hu : x ∈ T ∪ Λ := Finset.mem_union_left _ ht
      simp only [v, u, field, dite_eq_left hu, dite_eq_left ht, join_left h ξ η ht hu]
    · simp [v, u, field, hx, ht]
  have inside (x : Site) (hx : x ∈ neighborhood Λ) :
      v x = (fillRegion Λ (fillRegion T σ ξ) η x).val := by
    rw [← fill_join h]
    by_cases hu : x ∈ T ∪ Λ
    · simp [v, field, fillRegion, hu]
    · simp only [v, field, fillRegion, dite_eq_right hu, hb x hx hu]
  change Real.exp (β * ∑ e ∈ incidentBonds (T ∪ Λ), ⟪v e.1, v (target e)⟫_ℝ) = _
  rw [weight_fill, ← Real.exp_add, ← mul_add]
  apply congrArg (fun t : ℝ => Real.exp (β * t))
  rw [← Finset.sum_sdiff (incident_mono (Finset.subset_union_right (s₁ := T) (s₂ := Λ))),
    add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro e he
    rw [inside _ (endpoints_mem he).1, inside _ (endpoints_mem he).2]
    rfl
  · apply Finset.sum_congr rfl
    intro e he
    have hx := not_or.mp (mt mem_incident.mpr (Finset.mem_sdiff.mp he).2)
    rw [outside _ hx.1, outside _ hx.2]

private theorem centered_union (β : ℝ) (h : Disjoint T Λ) (b : Site → SpinSpace N)
    (σ : SpinConfiguration N)
    (hb : ∀ x ∈ neighborhood Λ, x ∉ T ∪ Λ → b x = (σ x).val)
    (F : C(SpinConfiguration N, ℝ)) :
    (∫ ζ, (F (fillRegion (T ∪ Λ) σ ζ) - resample β Λ F (fillRegion (T ∪ Λ) σ ζ)) *
      weight β (T ∪ Λ) b ζ ∂reference N (T ∪ Λ)) = 0 := by
  have hc := continuous_fill (T ∪ Λ) σ
  have hi := (((F.continuous.comp hc).sub ((continuous_resample β Λ F).comp hc)).mul
    (continuous_weight β (T ∪ Λ) b)).integrable_of_hasCompactSupport
      (μ := reference N (T ∪ Λ)) (.of_compactSpace _)
  refine (split_integral h hi).trans ?_
  apply integral_eq_zero_of_ae
  filter_upwards with ξ
  obtain ⟨c,hc'⟩ := factor_weight β h b σ hb ξ
  simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, Pi.zero_apply, fill_join, hc',
    ← mul_assoc, integral_mul_const, integral_centered, zero_mul]

/-- Consistency for a subregion. Only the exterior neighbors of the subregion
that fall outside the large volume must agree with the extension. -/
theorem integral_resample_of_boundary (β : ℝ) (h : Λ ⊆ Ω) (b : Site → SpinSpace N)
    (σ : SpinConfiguration N) (hb : ∀ x ∈ neighborhood Λ, x ∉ Ω → b x = (σ x).val)
    (F : C(SpinConfiguration N, ℝ)) :
    (∫ τ, F τ ∂(volumeLaw β Ω b σ).toMeasure) =
      ∫ τ, resample β Λ F τ ∂(volumeLaw β Ω b σ).toMeasure := by
  have hz := centered_union β (T := Ω \ Λ) (Λ := Λ)
    (Finset.disjoint_left.mpr fun _ ht hl => (Finset.mem_sdiff.mp ht).2 hl)
    b σ (by rw [Finset.sdiff_union_of_subset h]; exact hb) F
  rw [Finset.sdiff_union_of_subset h] at hz
  let G : C(SpinConfiguration N, ℝ) := ⟨fun τ => F τ - resample β Λ F τ,
    F.continuous.sub (continuous_resample β Λ F)⟩
  apply sub_eq_zero.mp
  rw [← integral_sub (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_resample β Λ F).integrable_of_hasCompactSupport (.of_compactSpace _))]
  change (∫ τ, G τ ∂(volumeLaw β Ω b σ).toMeasure) = 0
  rw [integral_volumeLaw]
  exact (congrArg (fun v : ℝ => v / ∫ ζ, weight β Ω b ζ ∂reference N Ω) hz).trans (zero_div _)

/-- Any boundary vectors and any extension are allowed as soon as the large
volume contains the subregion and both endpoints of every incident bond. -/
theorem integral_resample_of_interior (β : ℝ) (h : neighborhood Λ ⊆ Ω)
    (b : Site → SpinSpace N) (σ : SpinConfiguration N) (F : C(SpinConfiguration N, ℝ)) :
    (∫ τ, F τ ∂(volumeLaw β Ω b σ).toMeasure) =
      ∫ τ, resample β Λ F τ ∂(volumeLaw β Ω b σ).toMeasure :=
  integral_resample_of_boundary β ((subset_neighborhood Λ).trans h) b σ
    (fun _ hx hn => (hn (h hx)).elim) F

/-- For a genuine spin boundary, consistency holds right up to the edge. -/
theorem integral_resample_of_subset (β : ℝ) (h : Λ ⊆ Ω) (σ : SpinConfiguration N)
    (F : C(SpinConfiguration N, ℝ)) :
    resample β Ω F σ =
      resample β Ω ⟨_, continuous_resample β Λ F⟩ σ := by
  have he := integral_resample_of_boundary β h (fun x => (σ x).val) σ
    (fun _ _ _ => rfl) F
  exact (integral_volumeLaw β Ω _ σ F).symm.trans
    (he.trans (integral_volumeLaw β Ω _ σ ⟨_, continuous_resample β Λ F⟩))

end QFTModel.ONModel3D.StatisticalMechanics
end
