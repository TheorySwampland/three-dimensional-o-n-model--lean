module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Defect
import ONModel3D.StatisticalMechanics.Specification

/-! Local resampling error of the periodic mixture, continuity/quenched.md,
line 80. On an unmarked window the centered test has zero mean under the
erased law. On a marked window its uniform bound suffices. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory
open scoped Classical

theorem abs_integral_tilted_of_centered {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {V W F : Ω → ℝ} {C D : ℝ} (hv : Continuous V) (hw : Continuous W)
    (hf : Continuous F) (hb : ∀ x, |F x| ≤ C) (hd : ∀ x, |V x - W x| ≤ D)
    (hz : (∫ x, F x ∂μ.tilted W) = 0) :
    |∫ x, F x ∂μ.tilted V| ≤ C * (Real.exp (2 * D) - 1) := by
  have : IsProbabilityMeasure (μ.tilted V) := isProbabilityMeasure_tilted
    (hv.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  have : IsProbabilityMeasure (μ.tilted W) := isProbabilityMeasure_tilted
    (hw.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  have h (G : Ω → ℝ) (hc : Continuous G) (h0 : ∀ x, 0 ≤ G x + C)
      (he : (∫ x, G x ∂μ.tilted W) = 0) :
      (∫ x, G x ∂μ.tilted V) ≤ C * (Real.exp (2 * D) - 1) := by
    have hi (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
        (∫ x, G x + C ∂ρ) = (∫ x, G x ∂ρ) + C := by
      rw [integral_add (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
        (integrable_const C), integral_const, probReal_univ, one_smul]
    have ht := integral_tilted_le_exp_mul μ hv hw (F := fun x => G x + C)
      (hc.add continuous_const) h0 hd
    rw [hi, hi, he, zero_add] at ht
    linarith only [ht]
  refine abs_le.mpr ⟨?_, h F hf (fun x => by linarith only [(abs_le.mp (hb x)).1]) hz⟩
  have hn := h (fun x => -F x) hf.neg (fun x => by linarith only [(abs_le.mp (hb x)).2])
    (by rw [integral_neg, hz, neg_zero])
  rw [integral_neg] at hn
  linarith only [hn]

namespace Perturbation

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] (P : Perturbation N)
  {s x B : ℝ} {S : Finset Site}

private theorem abs_observe_sub_resample (β : ℝ) (Λ : Finset Site) (F : C(Pattern N S,ℝ))
    (σ : SpinConfiguration N) : |observe F σ - resample β Λ (observe F) σ| ≤ 2 * ‖F‖ := by
  have ho (τ : SpinConfiguration N) : ‖observe F τ‖ ≤ ‖F‖ :=
    F.norm_coe_le_norm (fun i => τ i.val)
  rw [← Real.norm_eq_abs, ← integral_updateLaw, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (ho σ) ?_)
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := (updateLaw β Λ σ).toMeasure) (ae_of_all _ ho)

theorem abs_resample_state_le (β : ℝ) (π : Site →+ T) (Λ : Finset Site) (hs : Valid s P.c)
    (hlin : ∀ v, |P.linear x v| ≤ B)
    (hp : Set.InjOn π (↑(neighborhood Λ ∪ S) : Set Site)) (F : C(Pattern N S,ℝ)) :
    |(∫ σ, observe F σ ∂(P.state β π hs x).toMeasure) -
      ∫ σ, resample β Λ (observe F) σ ∂(P.state β π hs x).toMeasure| ≤
      2 * ‖F‖ * ((Real.exp (2 * (s * Λ.card * B)) - 1) + s * Λ.card * ∑ i, P.c i) := by
  let G := fun σ => observe F σ - resample β Λ (observe F) σ
  let C := 2 * ‖F‖
  let δ := Real.exp (2 * (s * Λ.card * B)) - 1
  let M (ω : T → Option (Fin 3)) : ℝ := if ∀ a ∈ Λ, ω (π a) = none then 0 else 1
  have hG : Continuous G := (observe F).continuous.sub (continuous_resample _ _ _)
  have hC : 0 ≤ C := mul_nonneg zero_le_two (norm_nonneg _)
  have hδ : 0 ≤ δ := by
    obtain ⟨v⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
    have hB := (abs_nonneg _).trans (hlin v)
    have hs0 := hs.nonneg
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have hbound (ω : T → Option (Fin 3)) :
      |∫ η, G (extendPeriod π η) ∂(P.law β π s x ω).toMeasure| ≤ C * (δ + M ω) := by
    by_cases hω : ∀ a ∈ Λ, ω (π a) = none
    · rw [show M ω = 0 from ite_eq_left hω, add_zero]
      refine abs_integral_tilted_of_centered (torusLaw N β π).toMeasure (P.continuous_score s x ω)
        (P.continuous_eraseScore π Λ s x ω) (hG.comp (continuous_extendPeriod N π))
        (fun η => abs_observe_sub_resample β Λ F (extendPeriod π η))
        (P.abs_score_sub_eraseScore_le π Λ hs.nonneg hlin ω hω) ?_
      change (∫ η, G (extendPeriod π η) ∂(P.erasedLaw β π Λ s x ω).toMeasure) = 0
      rw [← integral_periodLaw π _ hG]
      unfold G
      rw [integral_sub ((observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((continuous_resample β Λ (observe F)).integrable_of_hasCompactSupport (.of_compactSpace _)),
        P.integral_resample_erased β π Λ s x ω hp F, sub_self]
    · rw [show M ω = 1 from ite_eq_right hω, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun η => ?_)).trans ?_
      · rw [Real.norm_eq_abs]
        exact abs_observe_sub_resample β Λ F _
      · rw [probReal_univ]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hδ) hC
  rw [← integral_sub ((observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_resample β Λ (observe F)).integrable_of_hasCompactSupport (.of_compactSpace _)),
    P.integral_state β π hs x hG]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ ω, C * (mass s P.c ω * δ + mass s P.c ω * M ω) := by
      refine Finset.sum_le_sum fun ω _ => ?_
      have hm := mass_nonneg hs.nonneg hs.coeff hs.total ω
      rw [abs_mul, abs_of_nonneg hm]
      refine (mul_le_mul_of_nonneg_left (hbound ω) hm).trans_eq ?_
      ring
    _ = C * (δ + ∑ ω, mass s P.c ω * M ω) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, sum_mass, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right (P.sum_mass_window_mark_le π Λ hs) δ) hC

end Perturbation
end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
