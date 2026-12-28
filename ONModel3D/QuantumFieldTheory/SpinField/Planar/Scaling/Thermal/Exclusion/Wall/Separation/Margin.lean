module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Hole

/-! The exact vacuum marginals of the resampled experiment.
The overlap of the two regions may contain the whole control ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory ProbabilityTheory StatisticalMechanics
open CenterPlane (observed observed_le measurable_observed)
open scoped ProbabilityTheory

variable {D J H : Set Site} {X : Reading}

theorem redraw_same (J : Set Site) (x : Site) (hx : x ∈ J) :
    ∀ᵐ z ∂jointDraw J, z.1 x = z.2 x := by
  have hm := observed_le 2 J
  have he : Measurable[observed 2 J] fun σ : Spin => σ x :=
    measurable_observed (measurable_pi_apply x) (fun _ _ h => h x hx)
  have hf := he.comp (@measurable_fst Spin Spin (observed 2 J) inferInstance)
  have hg := (measurable_pi_apply x).comp
    (@measurable_snd Spin Spin (observed 2 J) inferInstance)
  have hp : ∀ᵐ z ∂(vacuum.trim hm) ⊗ₘ condExpKernel vacuum (observed 2 J), z.1 x = z.2 x := by
    rw [compProd_trim_condExpKernel hm]
    let : MeasurableSpace (Spin × Spin) := (observed 2 J).prod
      (inferInstance : MeasurableSpace Spin)
    have hdiag : Measurable (Function.diag : Spin → Spin × Spin) :=
      (measurable_id'' hm).prodMk measurable_id
    exact (ae_map_iff hdiag.aemeasurable
      (measurableSet_eq_fun hf hg)).mpr (.of_forall fun _ => rfl)
  have ht : ∀ᵐ σ ∂vacuum, ∀ᵐ τ ∂redraw J σ, σ x = τ x :=
    ae_of_ae_trim hm (Measure.ae_ae_of_ae_compProd hp)
  exact Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun
    ((measurable_pi_apply x).comp measurable_fst)
    ((measurable_pi_apply x).comp measurable_snd)) ht

theorem pasted_right (h : D ∩ H ⊆ J) (hd : DependsOn X D) :
    ∀ᵐ z ∂jointDraw J, X (paste H z) = X z.2 := by
  classical
  have hs : ∀ᵐ z ∂jointDraw J, ∀ x : ↥J, z.1 x = z.2 x :=
    ae_all_iff.mpr fun x => redraw_same J x x.property
  filter_upwards [hs] with z hz
  apply hd
  intro x hx
  by_cases he : x ∈ H
  · rw [paste,keep_mem _ _ he]
    exact hz ⟨x,h ⟨hx,he⟩⟩
  simp [paste,keep,he]

theorem kept (J : Set Site) (hx : Valid X) (hh : DependsOn X H) :
    (∫ σ, X σ ∂replaced H J) = ∫ σ, X σ ∂vacuum := by
  have hi : Integrable (X ∘ Prod.fst) (jointDraw J) :=
    Integrable.of_bound (hx.1.comp measurable_fst).aestronglyMeasurable 1
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hx.abs _)
  rw [replaced,integral_map (paste_measurable H).aemeasurable hx.1.aestronglyMeasurable]
  refine (integral_congr_ae (.of_forall (paste_left H hh))).trans ?_
  exact (Measure.integral_compProd hi).trans (by simp)

theorem redrawn (h : D ∩ H ⊆ J) (hx : Valid X) (hd : DependsOn X D) :
    (∫ σ, X σ ∂replaced H J) = ∫ σ, X σ ∂vacuum := by
  have hi : Integrable (X ∘ Prod.snd) (jointDraw J) :=
    Integrable.of_bound (hx.1.comp measurable_snd).aestronglyMeasurable 1
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hx.abs _)
  rw [replaced,integral_map (paste_measurable H).aemeasurable hx.1.aestronglyMeasurable]
  refine (integral_congr_ae (pasted_right h hd)).trans ((Measure.integral_compProd hi).trans ?_)
  exact (integral_congr_ae (predictOld_eq J hx).symm).trans (integral_condExp (observed_le _ _))

open Filter

variable {ι : Type*} {l : Filter ι} {d h j w : ι → Set Site} {μ : ι → Measure Spin}

theorem Dominates.marginal
    (hu : Dominates l w (fun i => replaced (h i) (j i)) μ)
    (hs : ∀ᶠ i in l, d i ⊆ w i ∧ (d i ⊆ h i ∨ d i ∩ h i ⊆ j i)) :
    Dominates l d (fun _ => vacuum) μ := by
  intro ε hε
  obtain ⟨δ,hδ,h₁⟩ := hu _ hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h₁,hs] with i hi hs' X hx hd hX
  refine hi _ hx (hd.mono hs'.1) ?_
  rcases hs'.2 with h₀ | h₀
  · rwa [kept _ hx (hd.mono h₀)]
  rwa [redrawn h₀ hx hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
