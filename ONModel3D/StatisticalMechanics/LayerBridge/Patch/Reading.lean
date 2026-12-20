module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Delta

/-! An amplitude test in a subwindow can vary continuously with the observed
record. Integrate its comparison bound in the environment, os/vector/patch.md,
lines 22–35. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Amplitude (read direction profile)
open AxialComparison (otherBlock)
open Sign (Assignment)
open scoped unitInterval

variable {D T Λ B A : Finset Site} {β : ℝ} {ρ : Site → ℝ}
open Activation (pr continuous_pr Record)
open Amplitude (length_nonneg length_le continuous_length)
variable {N : ℕ+} {i j : Fin N} {μ : ProbabilityMeasure (SpinConfiguration N)}
  {l h w s : ℕ}

def reading (g : A ⊆ D) (β : ℝ) (G : Record i j → (↥A → I) → ℝ)
    (U : Record i j) : ℝ :=
  ∫ t, G U (read g t) ∂(squareLaw β D (Amplitude.length U)).toMeasure

theorem continuous_reading (g : A ⊆ D) (β : ℝ) {G : Record i j → (↥A → I) → ℝ}
    (hG : Continuous G.uncurry) : Continuous (reading g β G) := by
  let F (U : Record i j) : C(↥D → I,ℝ) :=
    ⟨fun t => G U (read g t), hG.comp (continuous_const.prodMk (Amplitude.continuous_read g))⟩
  have he (U : Record i j) : reading g β G U =
      Amplitude.mean D (Amplitude.aligned β D (Amplitude.length U)) (F U) :=
    integral_squareLaw _ _ _ (F U)
  change Continuous (fun U => reading g β G U)
  simp_rw [he, Amplitude.mean]
  have hc : Continuous (fun p : Record i j × (↥D → I) => F p.1 p.2) :=
    hG.comp (continuous_fst.prodMk ((Amplitude.continuous_read g).comp continuous_snd))
  have hi (f : Record i j → (↥D → I) → ℝ) (hf : Continuous f.uncurry) :
      Continuous (fun U => ∫ t, f U t ∂Amplitude.prior D) :=
    continuousOn_univ.mp (continuousOn_integral_of_compact_support (f := f) isCompact_univ
      hf.continuousOn (fun _ t _ ht => (ht (Set.mem_univ t)).elim))
  have hw := Amplitude.continuous_aligned i j β D
  exact (hi (fun U t => F U t * Amplitude.aligned β D (Amplitude.length U) t)
    (hc.mul hw)).div (hi (fun U => Amplitude.aligned β D (Amplitude.length U)) hw)
    (fun U => (Amplitude.positive_integral AxialComparison.amplitudePrior
      (Amplitude.continuous_density _ _ _ _ _) (Amplitude.density_pos β D (Amplitude.length U)
        (Amplitude.length U) 0)).ne')

theorem integrable_reading (g : A ⊆ D) (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N))
    {G : Record i j → (↥A → I) → ℝ} (hG : Continuous G.uncurry) :
    Integrable (fun ξ => reading g β G (pr i j ξ)) μ.toMeasure :=
  ((continuous_reading g β hG).comp (continuous_pr i j)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem reading_diff (g : A ⊆ D) (e : D ⊆ Λ) (hβ : 0 ≤ β) (ht : IsTranslationInvariant μ)
    (hs : ∀ x ∈ A, cell s x ⊆ D) {c : ℝ} (hc : 0 ≤ c)
    {G : Record i j → (↥A → I) → ℝ} (hG : Continuous G.uncurry)
    (ho : ∀ U : Record i j, ∀ a (x y : ↥A → I), (∀ b, b ≠ a → x b = y b) →
      |G U x - G U y| ≤ c * |balance (x a) - balance (y a)|) :
    (∫ ξ, |reading g β G (pr i j ξ) - reading (g.trans e) β G (pr i j ξ)| ∂μ.toMeasure) ≤
      A.card * (c * delta i j β μ s) := by
  let R (a : ↥A) (ξ : SpinConfiguration N) :=
    c * (bias β D (Amplitude.length (pr i j ξ)) ⟨a,g a.property⟩ -
      bias β Λ (Amplitude.length (pr i j ξ)) ⟨a,e (g a.property)⟩)
  have hr (a : ↥A) : Integrable (R a) μ.toMeasure :=
    (((continuous_bias_pr i j β D ⟨a,g a.property⟩).sub
      (continuous_bias_pr i j β Λ ⟨a,e (g a.property)⟩)).const_mul c).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  calc
    _ ≤ ∫ ξ, ∑ a, R a ξ ∂μ.toMeasure := by
      refine integral_mono ((integrable_reading g β μ hG).sub
        (integrable_reading (g.trans e) β μ hG)).abs (integrable_finsetSum _ (fun a _ => hr a))
        (fun ξ => ?_)
      let U := pr i j ξ
      exact abs_integral_read_sub_le g e hβ (length_nonneg U) (fun _ => c) (fun _ => hc)
        ⟨G U,hG.comp (continuous_const.prodMk continuous_id)⟩ (ho U)
    _ = ∑ a, ∫ ξ, R a ξ ∂μ.toMeasure := integral_finsetSum _ (fun a _ => hr a)
    _ ≤ ∑ _a : ↥A, c * delta i j β μ s := by
      refine Finset.sum_le_sum fun a _ => ?_
      unfold R
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_bias_sub_le i j hβ ht e
        ⟨a,g a.property⟩ (hs a a.property)) hc
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
