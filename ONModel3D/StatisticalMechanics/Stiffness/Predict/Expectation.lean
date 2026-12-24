module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Given
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic

/-! The conditional mean of a finite graph is the conditional expectation of its
Gibbs measure given the observed spins, continuity/predict-ward.md, lines 1–10. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open MeasureTheory Function LayerBridge.Capacity
open LeeYang (prior mean)
open Markov (spins)

variable {V : Type} [Fintype V] {N : ℕ+} {J : V → V → ℝ} {h : V → SpinSpace N}
  {S : Finset V} {F : (V → Spin N) → ℝ}

/-- Integrate the sites outside `S` before the sites of `S`. -/
theorem integral_splice_of_integrable [DecidableEq V] (S : Finset V) {f : (V → Spin N) → ℝ}
    (hf : Integrable f (prior V N)) : ∫ σ, f σ ∂prior V N =
      ∫ ξ, ∫ η, f (splice S η ξ) ∂prior V N ∂prior V N := by
  have : SFinite (prior V N) := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  have hs : MeasurePreserving (fun p : (V → Spin N) × (V → Spin N) => splice S p.1 p.2)
      ((prior V N).prod (prior V N)) (prior V N) :=
    measurePreserving_fst.comp (splice_preserving S)
  have h1 := integral_map hs.aemeasurable (f := f) (by rw [hs.map_eq]; exact hf.1)
  rw [hs.map_eq] at h1
  have hi : Integrable (fun p : (V → Spin N) × (V → Spin N) => f (splice S p.1 p.2))
      ((prior V N).prod (prior V N)) := hs.integrable_comp_of_integrable hf
  exact h1.trans (integral_prod_symm _ hi)

/-- The Gibbs measure of the finite graph. -/
def gibbs (J : V → V → ℝ) (h : V → SpinSpace N) : Measure (V → Spin N) :=
  (prior V N).tilted (spins J h)

theorem integrable_exp_spins : Integrable (fun σ => Real.exp (spins J h σ)) (prior V N) :=
  Mark.integrable_prior (Markov.continuous_spins J h).rexp

instance : IsProbabilityMeasure (gibbs J h) := isProbabilityMeasure_tilted integrable_exp_spins

theorem integral_gibbs (F : (V → Spin N) → ℝ) : ∫ σ, F σ ∂gibbs J h = mean (spins J h) F := by
  rw [gibbs, integral_tilted, mean, LeeYang.partition, div_eq_inv_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [smul_eq_mul]
  ring

/-- The information of the spins on `S`. -/
@[instance_reducible]
def observed (N : ℕ+) (S : Finset V) : MeasurableSpace (V → Spin N) :=
  MeasurableSpace.comap (fun σ (x : S) => σ x) inferInstance

omit [Fintype V] in
theorem observed_le (S : Finset V) :
    observed N S ≤ (inferInstance : MeasurableSpace (V → Spin N)) :=
  Measurable.comap_le (Measurable.of_eval fun x : S => measurable_pi_apply x.val)

variable [DecidableEq V]

/-- The conditional mean is a version of the conditional expectation. -/
theorem given_ae_eq_condExp (S : Finset V) (hF : Continuous F) :
    given J h S F =ᵐ[gibbs J h] (gibbs J h)[F | observed N S] := by
  have hH := Markov.continuous_spins J h
  have cg := continuous_given (J := J) (h := h) S hF
  have hb {G : (V → Spin N) → ℝ} (hG : Continuous G) : Integrable G (gibbs J h) :=
    hG.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ae_eq_condExp_of_forall_setIntegral_eq (observed_le S) (hb hF) (fun A _ _ => (hb cg).integrableOn)
    (fun A hA _ => ?_) ?_
  · have hA' : MeasurableSet A := observed_le S A hA
    obtain ⟨B, -, hBA⟩ := hA
    let G : (V → Spin N) → ℝ := A.indicator fun _ => 1
    have hG : DependsOn G (S : Set V) := fun σ τ he => by
      have h1 : σ ∈ A ↔ τ ∈ A := by
        rw [← hBA]
        have h2 : (fun x : S => σ x) = fun x : S => τ x := funext fun x => he x x.2
        simp only [Set.mem_preimage, h2]
      by_cases hσ : σ ∈ A
      · simp only [G, Set.indicator_of_mem hσ, Set.indicator_of_mem (h1.mp hσ)]
      · simp only [G, Set.indicator_of_notMem hσ, Set.indicator_of_notMem fun h => hσ (h1.mpr h)]
    have hmul (K : (V → Spin N) → ℝ) : ∫ σ in A, K σ ∂gibbs J h =
        mean (spins J h) fun σ => G σ * K σ := by
      rw [← integral_gibbs, ← integral_indicator hA']
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      by_cases hσ : σ ∈ A <;> simp [G, hσ]
    have hi {K : (V → Spin N) → ℝ} (hK : Continuous K) :
        Integrable (fun σ => G σ * K σ * Real.exp (spins J h σ)) (prior V N) := by
      have h1 := (Mark.integrable_prior (hK.mul hH.rexp)).indicator hA'
      refine h1.congr (ae_of_all _ fun σ => ?_)
      by_cases hσ : σ ∈ A <;> simp [G, hσ]
    have hmom {K : (V → Spin N) → ℝ} (hK : Continuous K) :
        ∫ σ, G σ * K σ * Real.exp (spins J h σ) ∂prior V N =
          ∫ ξ, G ξ * Markov.moment J h S K ξ ∂prior V N := by
      rw [integral_splice_of_integrable S (hi hK)]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      simp only [apply_splice hG, mul_assoc, integral_const_mul, Markov.moment]
    rw [hmul, hmul, mean, mean, hmom cg, hmom hF]
    refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun ξ => ?_))
    have h2 := (Markov.moment_one_pos J h S ξ).ne'
    have h3 (K : (V → Spin N) → ℝ) : Markov.moment J h S K ξ =
        given J h S K ξ * Markov.moment J h S (fun _ => 1) ξ := (div_mul_cancel₀ _ h2).symm
    dsimp only
    rw [h3, h3 F, given_of_dependsOn (given_dependsOn S F)]
  · -- The conditional mean is a continuous function of the observed spins.
    let τ₀ : V → Spin N := fun _ => ⟨EuclideanSpace.single ⟨0, N.pos⟩ 1, by simp⟩
    let E (z : S → Spin N) (x : V) : Spin N := if hx : x ∈ S then z ⟨x, hx⟩ else τ₀ x
    have cE : Continuous E := continuous_pi fun x => by
      by_cases hx : x ∈ S
      · simpa [E, hx] using continuous_apply (⟨x, hx⟩ : S)
      · simpa [E, hx] using continuous_const
    have h1 : given J h S F = (fun z => given J h S F (E z)) ∘ fun σ (x : S) => σ x := by
      funext σ
      exact given_dependsOn S F fun x hx => by simp [E, Finset.mem_coe.mp hx]
    rw [h1]
    exact ((cg.comp cE).measurable.comp (comap_measurable _)).aestronglyMeasurable

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
