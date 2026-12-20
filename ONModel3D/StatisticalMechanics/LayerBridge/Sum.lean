module

public import ONModel3D.StatisticalMechanics.LayerBridge.Score
public import ONModel3D.StatisticalMechanics.LayerBridge.Padded
public import ONModel3D.StatisticalMechanics.LayerBridge.Rim

/-! Mean endpoint scores and their tile estimate, ising-ii/lateral.md,
lines 46–55 and 75–79. Only tangential stationarity is used for the
law of the observed endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open MeasureTheory LayerChain

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def total (B : Finset Site) (hβ : 0 ≤ β) (ν : ProbabilityMeasure (SpinConfiguration N))
    (r : ℕ) (μ : ProbabilityMeasure (SpinConfiguration N)) : ℝ :=
  ∫ σ, score B hβ ν r σ ∂μ.toMeasure

theorem continuous_total (B : Finset Site) (hβ : 0 ≤ β)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (r : ℕ) :
    Continuous (total B hβ ν r) :=
  ProbabilityMeasure.continuous_integral_continuousMap _

theorem endpointMean_eq (D : Stack N) (hβ : 0 ≤ D.β) (r : ℕ)
    (μ : ProbabilityMeasure (SpinConfiguration N)) :
    endpointMean D hβ r μ = total D.B hβ D.μ r μ + meanLog D D.marginal / 2 := by
  change (∫ σ, endpoint D hβ r (fun i => σ i.val) ∂μ.toMeasure) = _
  simp_rw [endpoint_score]
  rw [integral_add ((score D.B hβ D.μ r).continuous.integrable_of_hasCompactSupport
    (.of_compactSpace _)) (integrable_const _), integral_const, probReal_univ, one_smul]
  rfl

theorem total_tile_le (k : Fin 3) (b m : ℕ) (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν)
    (r : ℕ) (hl : ∀ x : Site, x k = 0 → translate x μ = μ) {E : ℝ}
    (h : ∀ σ, |score (face k (radius b m)) hβ ν r σ -
      (∑ x ∈ centers k b m, score (move x (face k b)) hβ ν r σ)| ≤ E) :
    |total (face k (radius b m)) hβ ν r μ -
      ((centers k b m).card : ℝ) * total (face k b) hβ ν r μ| ≤ E := by
  have hi (B : Finset Site) : Integrable (score B hβ ν r) μ.toMeasure :=
    (score B hβ ν r).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm (x : Site) (hx : x ∈ centers k b m) :
      (∫ σ, score (move x (face k b)) hβ ν r σ ∂μ.toMeasure) = total (face k b) hβ ν r μ := by
    simp_rw [score_move _ _ ht]
    rw [← integral_translate x μ (score (face k b) hβ ν r).continuous,
      hl x (center_flat k b m x hx)]
    rfl
  have hs : (∫ σ, ∑ x ∈ centers k b m, score (move x (face k b)) hβ ν r σ ∂μ.toMeasure) =
      ((centers k b m).card : ℝ) * total (face k b) hβ ν r μ := by
    rw [integral_finsetSum _ (fun x _ => hi (move x (face k b))),
      Finset.sum_congr rfl hm, Finset.sum_const, nsmul_eq_mul]
  rw [← hs, total, ← integral_sub (hi _) (integrable_finsetSum _ fun x _ =>
    hi (move x (face k b))), ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := E)
    (ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact h σ)).trans_eq (by simp)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
