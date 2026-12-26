module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.History.Sample

/-! The posterior representation of a screened test at any point of a segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory ProbabilityTheory Finset Report Screen Table.Moment

variable {Ω V I : Type} {p : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {K l b : ℕ} {P : Protocol V K}
    {q : V → Ω → ℝ} {μ : Measure Ω} {ξ : Record K} {ζ : Record K → Ω → ℝ}

/-- The test on the reports takes values between zero and one, for every spin
configuration. Its average over unseen reports is an ordinary bounded weight. -/
structure Weight (ζ : Record K → Ω → ℝ) : Prop where
  measurable : ∀ ξ, Measurable (ζ ξ)
  nonneg : ∀ ξ σ, 0 ≤ ζ ξ σ
  le_one : ∀ ξ σ, ζ ξ σ ≤ 1

namespace Weight

theorem tame_test (h : Weight ζ) (ξ : Record K) : Tame (ζ ξ) :=
  ⟨h.measurable ξ, 1, fun σ => by rw [abs_of_nonneg (h.nonneg ξ σ)]; exact h.le_one ξ σ⟩

theorem lower (h : Weight ζ) (hq : Regular q μ) (σ : Ω) :
    0 ≤ P.ahead q l ζ ξ σ := ahead_nonneg hq fun ξ => h.nonneg ξ σ

theorem upper (h : Weight ζ) (hq : Regular q μ) (σ : Ω) :
    P.ahead q l ζ ξ σ ≤ 1 := ahead_le_one hq fun ξ => h.le_one ξ σ

theorem bounded_ahead (h : Weight ζ) (hq : Signal q) (μ : Measure Ω)
    (P : Protocol V K) (l : ℕ) (ξ : Record K) : Bounded (P.ahead q l ζ ξ) := by
  have hq' := hq.regular μ
  refine ⟨?_, 1, fun σ => ?_⟩
  · unfold Protocol.ahead
    exact (Finset.measurable_fun_sum _ fun η _ =>
      (h.measurable η).mul (tame_like (P := P) hq K η).1).div
        (Finset.measurable_fun_sum _ fun η _ => (tame_like (P := P) hq K η).1)
  · rw [abs_of_nonneg (h.lower hq' σ)]
    exact h.upper hq' σ

variable [IsProbabilityMeasure μ]

/-- The screened mean is an integral against the ordinary posterior times the
probability of passing the test given the spin configuration. -/
theorem integral (h : Weight ζ) (hq : Signal q) {F : Ω → ℝ} (hF : Bounded F) :
    P.cond q μ l (fun η σ => ζ η σ * F σ) ξ =
      ∫ σ, P.ahead q l ζ ξ σ * F σ ∂posterior P q μ l ξ := by
  have hq' := hq.regular μ
  have h₁ (η) := ((bounded (h.tame_test η)).mul hF).integrable μ
  have h₂ (η) := ((h.bounded_ahead hq μ P l η).mul hF).integrable μ
  rw [← cond_eq_posterior hq' (h₂ ξ),
    ← cond_ahead (Ψ := fun _ => F) hq' (fun σ => known_const (F σ)) h₁ h₂]
  exact P.cond_congr fun η hη σ =>
    congrArg (· * F σ) (known_ahead _ _ _ σ _ _ (mem_block.mp hη)).symm

/-- The two independent copies in the screen can also be integrated by this
posterior representation. -/
theorem pair [Fintype I] (h : Weight ζ) (hq : Signal q) {D : I → Ω → ℝ}
    (hD : ∀ i, Bounded (D i)) (n : ℕ) :
    let ρ := posterior P q μ l ξ
    let g := P.ahead q l ζ ξ
    P.pair q μ l (fun ξ₁ σ₁ ξ₂ σ₂ => ζ ξ₁ σ₁ * ζ ξ₂ σ₂ *
      (∑ a, D a σ₁ * D a σ₂) ^ n) ξ =
      ∫ x : Ω × Ω, g x.1 * g x.2 * (∑ a, D a x.1 * D a x.2) ^ n ∂ρ.prod ρ := by
  classical
  intro ρ g
  have hq' := hq.regular μ
  have : IsProbabilityMeasure ρ := probability_posterior hq'
  have hg : Bounded g := h.bounded_ahead hq μ P l ξ
  let t (v : Fin n → I) (σ : Ω) := ∏ j, D (v j) σ
  have ht (v) : Bounded (t v) := Bounded.prod _ fun j => hD (v j)
  have hu (v) := hg.mul (ht v)
  have hd (a : I) (_ : Record K) : Tame (D a) := tame (hD a)
  have hp := pair_pow (J := Fin n) (P := P) (l := l) (ξ := ξ) hq'
    h.tame_test h.tame_test hd hd
  rw [Fintype.card_fin] at hp
  rw [hp]
  have he (x : Ω × Ω) : g x.1 * g x.2 * (∑ a, D a x.1 * D a x.2) ^ n =
      ∑ v : Fin n → I, (g x.1 * t v x.1) * (g x.2 * t v x.2) := by
    have he' := inner_pow (J := Fin n) (fun a => D a x.1) (fun a => D a x.2)
    rw [Fintype.card_fin] at he'
    rw [he', mul_sum]
    exact sum_congr rfl fun v _ => by unfold t; ring
  simp_rw [he]
  rw [integral_finsetSum _ fun v _ => (((hu v).comp measurable_fst).mul
    ((hu v).comp measurable_snd)).integrable _]
  refine sum_congr rfl fun v _ => ?_
  rw [h.integral hq (ht v)]
  exact (integral_pair_mul (fun σ => g σ * t v σ) (fun σ => g σ * t v σ) ρ).symm

end Weight

/-- A test at the right endpoint only sees the past, and through the segment
all the queried coordinates are also in the past. -/
structure Screened {Ω V : Type} {K : ℕ} (P : Protocol V K) (q : V → Ω → ℝ)
    (p : MeasurableSpace Ω) [MeasurableSpace Ω] (b : ℕ) (ζ : Record K → Ω → ℝ) : Prop extends Weight ζ where
  signal : Signal q
  stop : b ≤ K
  behind : ∀ k : Fin K, k.val < b → Measurable[p] (q (P.site k))
  past : ∀ η, Measurable[p] (ζ η)
  known : ∀ σ, Known b fun η => ζ η σ

variable [IsProbabilityMeasure μ] {κ : Kernel Ω Ω}

theorem Screened.integral_past (h : Screened P q p b ζ) (hp : Past p μ κ) (hl : l ≤ b)
    {F : Ω → ℝ} (hF : Bounded F) :
    P.cond q μ l (fun η σ => ζ η σ * F σ) ξ =
      ∫ σ, P.ahead q l ζ ξ σ * ∫ τ, F τ ∂κ σ ∂posterior P q μ l ξ := by
  refine (cond_past h.signal hp hl h.stop h.behind h.past h.toWeight.tame_test
    (H := fun _ => F) (fun _ => tame hF) h.known (known_const _)).trans ?_
  exact h.toWeight.integral h.signal (bounded (hp.tame (tame hF)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
