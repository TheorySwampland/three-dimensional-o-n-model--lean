module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Cap
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Keep
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Drift

/-! The kept event of the stopping argument: it passes the tests of the segments and the tests before
the first report, and the readings are bounded on it, positive/companion.md (1), positive/single.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open Finset MeasureTheory

variable {V Ω : Type} [MeasurableSpace Ω] {K : ℕ} {P : Protocol V K} {q : V → Ω → ℝ} {μ : Measure Ω}

/-- The later reports do not change a function of the configuration. -/
theorem ahead_const (hq : Regular q μ) (k : ℕ) (f : Ω → ℝ) (ξ : Record K) (ω : Ω) :
    P.ahead q k (fun _ => f) ξ ω = f ω := Screen.ahead_known hq (known_const (f ω))

theorem total_const [IsProbabilityMeasure μ] (hq : Regular q μ) (f : Ω → ℝ) (hf : Integrable f μ) :
    P.total q μ (fun _ => f) = ∫ ω, f ω ∂μ := by
  have h₁ (ω : Ω) : ∑ ξ, P.like q K ξ ω = 2^K := P.sum_like_top q ω
  rw [Protocol.total,← integral_finsetSum _ fun ξ _ => ?_]
  · have h₂ : (fun ω => ∑ ξ, f ω * P.like q K ξ ω) = fun ω => f ω * 2^K :=
      funext fun ω => by rw [← mul_sum,h₁]
    rw [h₂,integral_mul_const,mul_div_assoc,div_self (by positivity),mul_one]
  · exact P.integrable_mul hq K ξ hf

/-- The kept event for the tests of the segments, the tests before the first report and a bound of
the readings. -/
theorem exists_event [IsProbabilityMeasure μ] (hq : Signal q) {I : Type} [Fintype I]
    {pass : I → Record K → Ω → ℝ} (hp : ∀ b ξ ω, pass b ξ ω = 0 ∨ pass b ξ ω = 1)
    (hpm : ∀ b ξ, Measurable (pass b ξ)) (O : Finset ℕ) {ζ : ℕ → Ω → ℝ}
    (hζ : ∀ r ω, ζ r ω = 0 ∨ ζ r ω = 1) (hζm : ∀ r, Measurable (ζ r)) {g₀ : Ω → ℝ}
    (hg₀ : ∀ ω, g₀ ω = 0 ∨ g₀ ω = 1) (hg₀m : Measurable g₀) {e₀ e₁ e₂ : ℝ}
    (h₀ : ∫ ω, (1 - g₀ ω) ∂μ ≤ e₀) (h₁ : ∑ b, P.total q μ (fun ξ ω => 1 - pass b ξ ω) ≤ e₁)
    (h₂ : ∑ r ∈ O, ∫ ω, (1 - ζ r ω) ∂μ ≤ e₂) : ∃ g : ℕ → Record K → Ω → ℝ,
      Keeping P q pass g ∧ (∀ r ∈ O, ∀ k ξ ω, g k ξ ω ≤ 2 * ζ r ω) ∧ (∀ k ξ ω, g k ξ ω ≤ g₀ ω) ∧
        (P.total q μ fun ξ ω => 1 - g K ξ ω) ≤ e₀ + 2 * (e₁ + e₂) := by
  have hr := hq.regular μ
  obtain ⟨g,g₁,g₂,g₃,g₄,g₅,g₆,g₇,g₈⟩ := Screen.keep_holds P q μ hq (I ⊕ {r // r ∈ O})
    (Sum.elim pass fun r _ => ζ r.val) g₀ hg₀m hg₀
    (fun b ξ => by rcases b with b | r; exacts [hpm b ξ,hζm r.val])
    (fun b ξ ω => by rcases b with b | r; exacts [hp b ξ ω,hζ r.val ω])
  refine ⟨g,⟨g₁,g₂,g₃,g₄,fun b k ξ ω => g₅ (.inl b) k ξ ω,fun b ξ ω => g₆ (.inl b) ξ ω⟩,
    fun r hr' k ξ ω => ?_,g₇,g₈.trans ?_⟩
  · have h₃ := g₅ (.inr ⟨r,hr'⟩) k ξ ω
    change g k ξ ω ≤ 2 * P.ahead q k (fun _ => ζ r) ξ ω at h₃
    rwa [ahead_const hr] at h₃
  · rw [Fintype.sum_sum_type]
    have h₃ : ∑ r : {r // r ∈ O}, P.total q μ (fun ξ ω =>
        1 - (Sum.elim pass fun r _ => ζ r.val : I ⊕ {r // r ∈ O} → _) (.inr r) ξ ω) =
          ∑ r ∈ O, ∫ ω, (1 - ζ r ω) ∂μ := by
      rw [← sum_coe_sort O]
      refine sum_congr rfl fun r _ => ?_
      have hi : Integrable (ζ r.val) μ :=
        Integrable.of_bound (hζm r.val).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
          rcases hζ r.val ω with k | k <;> rw [k] <;> norm_num)
      exact total_const hr (fun ω => 1 - ζ r.val ω) ((integrable_const 1).sub hi)
    rw [h₃]
    have h₄ : ∑ b, P.total q μ (fun ξ ω =>
        1 - (Sum.elim pass fun r _ => ζ r.val : I ⊕ {r // r ∈ O} → _) (.inl b) ξ ω) =
          ∑ b, P.total q μ (fun ξ ω => 1 - pass b ξ ω) := rfl
    rw [h₄]
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
