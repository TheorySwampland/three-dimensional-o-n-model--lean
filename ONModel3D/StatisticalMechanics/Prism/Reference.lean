module

public import ONModel3D.StatisticalMechanics.Prism.Bonds
public import ONModel3D.StatisticalMechanics.LayerChain.Stack

/-! Independent restrictions of the Gibbs law at inverse temperature zero
give the product reference for free columns. See ising-ii/prism/bridge.md,
lines 3–8 and 40–49. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open MeasureTheory

variable {N : ℕ+} {ρ : ProbabilityMeasure (SpinConfiguration N)} {D E : Finset Site}

theorem depends_rowAt (k : Fin 3) (B : Finset Site) (t : ℤ) :
    DependsOn (rowAt (N := N) k B t) (level k B t : Set Site) := by
  intro σ τ h
  funext u
  apply h (u.val + (Pi.single k t : Site))
  rw [Finset.mem_coe, add_comm]
  exact (mem_move _ _).mpr u.property

theorem depends_freeWeight (β : ℝ) (D : Finset Site) :
    DependsOn (freeWeight (N := N) β D) (D : Set Site) :=
  fun _ _ h => congrArg (weight β D 0) (funext fun u => h u.val u.property)

private theorem integral_fill (hρ : IsGibbsState 0 ρ) (D : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) :
    (∫ σ, F σ ∂ρ.toMeasure) = ∫ σ, ∫ η, F (fillRegion D σ η) ∂reference N D ∂ρ.toMeasure := by
  rw [integral_update_of_gibbs hρ D
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [integral_updateLaw, resample, finiteExpectation, weight, zero_mul,
    Real.exp_zero, mul_one, integral_const, probReal_univ, one_smul, div_one]

theorem integral_reference (hρ : IsGibbsState 0 ρ) (D : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) (hd : DependsOn (⇑F) (D : Set Site))
    (τ : SpinConfiguration N) :
    (∫ σ, F σ ∂ρ.toMeasure) = ∫ η, F (fillRegion D τ η) ∂reference N D := by
  have he (σ : SpinConfiguration N) (η : Pattern N D) :
      F (fillRegion D σ η) = F (fillRegion D τ η) := by
    apply hd
    intro x hx
    simp only [fillRegion, dite_eq_left (show x ∈ D from hx)]
  rw [integral_fill hρ D F]
  simp_rw [he]
  rw [integral_const, probReal_univ, one_smul]

theorem integral_split (hρ : IsGibbsState 0 ρ) (h : Disjoint D E)
    (F : C(SpinConfiguration N × SpinConfiguration N, ℝ))
    (hd : ∀ τ, DependsOn (fun σ => F (σ, τ)) (D : Set Site))
    (he : ∀ σ, DependsOn (fun τ => F (σ, τ)) (E : Set Site)) :
    (∫ σ, F (σ, σ) ∂ρ.toMeasure) = ∫ σ, ∫ τ, F (σ, τ) ∂ρ.toMeasure ∂ρ.toMeasure := by
  let G : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => F (σ, σ), F.continuous.comp (continuous_id.prodMk continuous_id)⟩
  refine (integral_fill hρ E G).trans (integral_congr_ae ?_)
  filter_upwards with σ
  let H : C(SpinConfiguration N, ℝ) :=
    ⟨fun τ => F (σ, τ), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine Eq.trans ?_ (integral_reference hρ E H (he σ) σ).symm
  apply integral_congr_ae
  filter_upwards with η
  change F (fillRegion E σ η, fillRegion E σ η) = F (σ, fillRegion E σ η)
  apply hd
  intro x hx
  exact dite_eq_right (Finset.disjoint_left.mp h hx)

theorem integral_independent (hρ : IsGibbsState 0 ρ) (h : Disjoint D E)
    (F G : C(SpinConfiguration N, ℝ))
    (hd : DependsOn (⇑F) (D : Set Site)) (he : DependsOn (⇑G) (E : Set Site)) :
    (∫ σ, F σ * G σ ∂ρ.toMeasure) = (∫ σ, F σ ∂ρ.toMeasure) * ∫ τ, G τ ∂ρ.toMeasure := by
  let T : C(SpinConfiguration N × SpinConfiguration N, ℝ) :=
    ⟨fun p => F p.1 * G p.2,
      (F.continuous.comp continuous_fst).mul (G.continuous.comp continuous_snd)⟩
  refine (integral_split hρ h T (fun _ _ _ h' => congrArg (· * _) (hd h'))
    (fun _ _ _ h' => congrArg (_ * ·) (he h'))).trans ?_
  change (∫ σ, ∫ τ, F σ * G τ ∂ρ.toMeasure ∂ρ.toMeasure) = _
  simp only [integral_const_mul, integral_mul_const]

theorem integral_rowAt (hρ : IsGibbsState 0 ρ) (k : Fin 3) (B : Finset Site) (t : ℤ)
    (F : C(Pattern N B, ℝ)) :
    (∫ σ, F (rowAt k B t σ) ∂ρ.toMeasure) = ∫ η, F η ∂reference N B := by
  let G : C(SpinConfiguration N, ℝ) := F.comp ⟨rowAt k B t, continuous_rowAt k B t⟩
  refine (LayerChain.integral_zero_update hρ B (Pi.single k t) G).trans ?_
  simp only [G, ContinuousMap.comp_apply, ContinuousMap.coe_mk, rowAt, LayerChain.shiftRead_fill,
    integral_const, probReal_univ, one_smul]

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
