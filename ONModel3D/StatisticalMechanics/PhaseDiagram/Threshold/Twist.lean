module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Twist
public import ONModel3D.StatisticalMechanics.PhaseDiagram.TorusDLR

/-! Local rotations in a periodic law on an injective finite chart,
continuity/cut.md, lines 85–125. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open MeasureTheory Infrared

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}

private theorem resample_local (β : ℝ) {Λ S : Finset Site}
    (hp : Set.InjOn p (↑(neighborhood Λ ∪ S) : Set Site))
    (G : C(SpinConfiguration N, ℝ))
    (hd : ∀ σ τ, (∀ x ∈ neighborhood Λ ∪ S, σ x = τ x) → G σ = G τ) :
    (∫ σ, G σ ∂(torusState N β p).toMeasure) =
      ∫ σ, resample β Λ G σ ∂(torusState N β p).toMeasure := by
  let D := neighborhood Λ ∪ S
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure (torusState N β p).toMeasure
  let F : C(Pattern N D, ℝ) := ⟨_, G.continuous.comp (continuous_fill D τ)⟩
  have he : G = observe F := by
    ext σ
    refine hd σ (fillRegion D τ (fun i => σ i.val)) fun x hx => ?_
    rw [fillRegion, dite_eq_left (show x ∈ D from hx)]
  have hp' : Set.InjOn p (↑(neighborhood Λ ∪ D) : Set Site) := by
    rwa [Finset.union_eq_right.mpr (show neighborhood Λ ⊆ D from Finset.subset_union_left)]
  rw [he]
  exact integral_resample_torus β hp' F

theorem torus_twist (β : ℝ) (Λ S : Finset Site)
    (hp : Set.InjOn p (↑(neighborhood Λ ∪ S) : Set Site))
    (U : Site → SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (hU : ∀ x ∉ Λ, U x = LinearIsometryEquiv.refl ℝ _)
    (F : SpinConfiguration N → ℝ) (hF : Continuous F)
    (hdep : ∀ σ τ : SpinConfiguration N, (∀ x ∈ S, σ x = τ x) → F σ = F τ) :
    (∫ σ, F (twist U σ) * Real.exp (β * (Pressure.energy N (incidentBonds Λ) (twist U σ) -
      Pressure.energy N (incidentBonds Λ) σ)) ∂(torusState N β p).toMeasure) =
      ∫ σ, F σ ∂(torusState N β p).toMeasure := by
  let E := Pressure.energy N (incidentBonds Λ)
  let G : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => F (twist U σ) * Real.exp (β * (E (twist U σ) - E σ)),
      (hF.comp (continuous_twist U)).mul (continuous_const.mul
        ((E.continuous.comp (continuous_twist U)).sub E.continuous)).rexp⟩
  have hE (σ τ : SpinConfiguration N) (he : ∀ x ∈ neighborhood Λ, σ x = τ x) :
      E σ = E τ := by
    rw [Pressure.energy_apply, Pressure.energy_apply]
    refine Finset.sum_congr rfl fun e he' => ?_
    rw [bondValue_apply, bondValue_apply, he _ (endpoints_mem he').1, he _ (endpoints_mem he').2]
  have hG (σ τ : SpinConfiguration N) (he : ∀ x ∈ neighborhood Λ ∪ S, σ x = τ x) :
      G σ = G τ := by
    have ht (x) (hx : x ∈ neighborhood Λ ∪ S) : twist U σ x = twist U τ x :=
      congrArg (rotatePoint (U x)) (he x hx)
    change F (twist U σ) * Real.exp (β * (E (twist U σ) - E σ)) =
      F (twist U τ) * Real.exp (β * (E (twist U τ) - E τ))
    rw [hdep _ _ (fun x hx => ht x (Finset.mem_union_right _ hx)),
      hE _ _ (fun x hx => ht x (Finset.mem_union_left _ hx)),
      hE _ _ (fun x hx => he x (Finset.mem_union_left _ hx))]
  refine (resample_local β hp G hG).trans (Eq.trans ?_
    (resample_local β hp ⟨F, hF⟩ (fun σ τ h =>
      hdep σ τ fun x hx => h x (Finset.mem_union_right _ hx))).symm)
  exact integral_congr_ae (ae_of_all _ fun σ => finiteExpectation_twist β Λ U hU F σ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
