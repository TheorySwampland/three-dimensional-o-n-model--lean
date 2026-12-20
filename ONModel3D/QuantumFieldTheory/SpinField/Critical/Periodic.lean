module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tuple
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Covariance

/-! Joint moment positivity on finite periodic quotients and their
thermodynamic limits. These results do not assume purity or uniqueness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]
  {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The periodic interaction is a ferromagnetic sum on the labelled
bonds of the finite quotient. -/
theorem positive_torus (N : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (p : Site →+ T) :
    HasPositiveSpinMoments (torusState N β p) := by
  intro n l x
  rw [spinMoment, torusState, integral_periodLaw p _ (continuous_spinProduct l x),
    integral_torusLaw]
  refine div_nonneg ?_ (torusPartition_pos N β p).le
  let G (η : PeriodicConfig N T) := β * torusEnergy p η
  have hc : Continuous G := continuous_const.mul (continuous_torusEnergy N p)
  let u (e : T × Fin 3) := e.1
  let v (e : T × Fin 3) := e.1 + p (Pi.single e.2 1)
  have h (η : PeriodicConfig N T) :
      G η = ∑ e, β * ⟪(η (u e)).val, (η (v e)).val⟫_ℝ := by
    simp only [G, torusEnergy, Fintype.sum_prod_type, Finset.mul_sum, u, v]
  exact integral_monomial_exp_nonneg u v (fun _ => β) (fun _ => hβ) hc h l (p ∘ x)

/-- Joint moment positivity survives any weak limit on spin space. -/
theorem positive_of_tendsto {ι : Type} {l : Filter ι} [l.NeBot]
    {ρ : ι → ProbabilityMeasure (SpinConfiguration N)}
    (hρ : Tendsto ρ l (𝓝 ν)) (hp : ∀ᶠ j in l, HasPositiveSpinMoments (ρ j)) :
    HasPositiveSpinMoments ν := by
  intro n b x
  refine ge_of_tendsto (((continuous_spinMoment b x).tendsto ν).comp hρ) ?_
  filter_upwards [hp] with j hj
  exact hj n b x

/-- Every positive-temperature dyadic cluster law has this positivity,
also when the temperature is varied through the approximation. -/
theorem positive_dyadic_limit {β : ℝ} (hβ : 0 < β) {t : ℕ → ℝ}
    {φ : ℕ → ℕ} (ht : Tendsto t atTop (𝓝 β))
    (hu : Tendsto (fun k => torusState N (t k) (dyadicProjection (φ k))) atTop (𝓝 ν)) :
    HasPositiveSpinMoments ν := by
  apply positive_of_tendsto hu
  filter_upwards [ht.eventually_const_le hβ] with k hk
  exact positive_torus N hk _

/-- At the specified bulk threshold there is one stationary, internally
symmetric Gibbs law with nonnegative moments of every component word. -/
theorem exists_positive_periodic_limit (N : ℕ+) :
    ∃ (ν : ProbabilityMeasure (SpinConfiguration N)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun k => torusState N (criticalBeta N) (dyadicProjection (φ k))) atTop (𝓝 ν) ∧
      IsTranslationInvariant ν ∧ IsGibbsState (criticalBeta N) ν ∧
      (∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N,
        MeasurePreserving (rotate U) ν.toMeasure ν.toMeasure) ∧ HasPositiveSpinMoments ν := by
  obtain ⟨ν,φ,hφ,hu,hs,hg,hr⟩ := exists_critical_periodic_limit N
  refine ⟨ν,φ,hφ,hu,hs,hg,fun U => ?_,positive_of_tendsto hu
    (Eventually.of_forall fun _ => positive_torus N (criticalBeta_nonneg N) _)⟩
  exact ⟨(rotateConfig U).measurable, congrArg ProbabilityMeasure.toMeasure (hr U)⟩

/-- Unconditional weak extraction in every spin dimension from a fixed
Gibbs law at the given threshold. Purity and higher moments are separate. -/
theorem exists_critical_weak_subseq (N : ℕ+) :
    ∃ (ν : ProbabilityMeasure (SpinConfiguration N)) (z : Spacing → Spacing)
      (F : Spacing → SpinConfiguration N → Field N),
      IsTranslationInvariant ν ∧ IsGibbsState (criticalBeta N) ν ∧
      (∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N,
        MeasurePreserving (rotate U) ν.toMeasure ν.toMeasure) ∧
      HasPositiveSpinMoments ν ∧ IsLatticeField z F ∧
      ∀ a : ℕ → Spacing, Vanishing a →
        ∃ (k : ℕ → ℕ) (μ : FieldLaw N), StrictMono k ∧ Vanishing (a ∘ k) ∧
          Tendsto (fun j => ν.map (F ((a ∘ k) j))) atTop (𝓝 μ) := by
  obtain ⟨ν,_,_,_,hs,hg,hr,hp⟩ := exists_positive_periodic_limit N
  let z := varianceUnit ν hp.twoPoint_nonneg
  have hF := isLatticeField (N := N) z
  refine ⟨ν,z,latticeField z,hs,hg,hr,hp,hF,fun a ha => ?_⟩
  obtain ⟨k,μ,hk,hμ⟩ := exists_weak_subseq_of_nonneg hs hF a
  exact ⟨k,μ,hk,ha.subseq hk,hμ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
