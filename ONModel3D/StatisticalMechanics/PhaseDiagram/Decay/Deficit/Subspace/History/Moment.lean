module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.History.Weight

/-! Conditional moment transfer at a screened history, slow/subspace.md (1), (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory ProbabilityTheory Finset Report Screen Table.Moment

variable {Ω V I J : Type} {p : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {K l b r : ℕ}
    {P : Protocol V K} {q : V → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Record K} {ζ : Record K → Ω → ℝ} {κ : Kernel Ω Ω} [IsMarkovKernel κ]
    [Fintype I] [Fintype J] {U : I → Ω → ℝ} {G : J → Ω → ℝ}

/-- Coarse entries centred at a given value and paired with the fine table. -/
def term (U : I → Ω → ℝ) (G : J → Ω → ℝ) (o : I → ℝ) {c : ℕ}
    (v : Fin c → I) (y : J) (σ : Ω) : ℝ := (∏ a, (U (v a) σ - o (v a))) * G y σ

omit [Fintype I] [Fintype J] in
theorem term_bounded (hU : ∀ i, Bounded (U i)) (hG : ∀ y, Bounded (G y)) (o : I → ℝ)
    {c : ℕ} (v : Fin c → I) (y : J) : Bounded (term U G o v y) :=
  (Bounded.prod _ fun a => (hU (v a)).sub (.const _)).mul (hG y)

/-- The square root of the sum over all the coarse and fine entries. -/
def mixedNorm (U : I → Ω → ℝ) (G : J → Ω → ℝ) (E F : (Ω → ℝ) → ℝ) (c : ℕ) : ℝ :=
  Real.sqrt (∑ v : Fin c → I, ∑ y, F (term U G (fun a => E (U a)) v y) ^ 2)

/-- Screening in the version of the actual prediction by the past. -/
def OverlapTest (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω)
    (ζ : Record K → Ω → ℝ) (l : ℕ) (ξ : Record K) (M : I → Ω → ℝ)
    (o : I → ℝ) (r : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 4*r →
    P.pair q μ l (fun ξ₁ σ₁ ξ₂ σ₂ => ζ ξ₁ σ₁ * ζ ξ₂ σ₂ *
      |∑ a, (M a σ₁ - o a) * (M a σ₂ - o a)| ^ (2*k)) ξ ≤ (r:ℝ)^((0.53:ℝ) * (2*k))

theorem overlap_posterior (hζ : Weight ζ) (hq : Signal q)
    {M : I → Ω → ℝ} {o : I → ℝ} (ht : OverlapTest P q μ ζ l ξ M o r)
    (hU : ∀ i, Bounded (U i)) (hM : ∀ i, M i =ᵐ[μ] fun σ => ∫ τ, U i τ ∂κ σ)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 2*r) :
    let ρ := Screen.posterior P q μ l ξ
    let g := P.ahead q l ζ ξ
    (∫ x : Ω × Ω, g x.1 * g x.2 * (∑ i, ((∫ τ, U i τ ∂κ x.1) - o i) *
      ((∫ τ, U i τ ∂κ x.2) - o i)) ^ (2*k) ∂ρ.prod ρ) ≤
        (((2*r : ℕ):ℝ)^(0.53:ℝ)) ^ (2*k) := by
  have hD (i : I) : Bounded (fun σ => (∫ τ, U i τ ∂κ σ) - o i) :=
    (((hU i).comp measurable_snd).kernel κ).sub (.const _)
  have hs := ht k hk (by omega)
  rw [pair_version hM, hζ.pair hq hD] at hs
  refine hs.trans ?_
  rw [show (2:ℝ) * k = ↑(2*k : ℕ) by push_cast; rfl,
    Real.rpow_mul_natCast (Nat.cast_nonneg r)]
  exact pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (by omega)) (by norm_num)) _

/-- Transfer of the conditional tensors to one actual history, using the same
test for all the lower orders. -/
theorem history (hs : Screened P q p b ζ) (hp : Past p μ κ) (hl : l ≤ b)
    (hU : ∀ i, Bounded (U i)) (hG : ∀ y, Bounded (G y)) {M : I → Ω → ℝ}
    (hM : ∀ i, M i =ᵐ[μ] fun σ => ∫ τ, U i τ ∂κ σ)
    (ht : OverlapTest P q μ ζ l ξ M (fun i => P.cond q μ l (fun _ => U i) ξ) r)
    {c : ℕ} (hc : c ≤ 2*r) :
    mixedNorm U G (fun H => P.cond q μ l (fun _ => H) ξ)
        (fun H => P.cond q μ l (fun η σ => ζ η σ * H σ) ξ) c ≤
      ∑ a ∈ range (c+1), (c.choose a:ℝ) * ((2*r : ℕ):ℝ)^(0.265 * ((c:ℝ) - a)) *
        Real.sqrt (P.cond q μ l (fun _ => energy κ U G a) ξ) := by
  let ρ := Screen.posterior P q μ l ξ
  let o (i : I) := P.cond q μ l (fun _ => U i) ξ
  have hq := hs.signal.regular μ
  have : IsProbabilityMeasure ρ := probability_posterior hq
  have hζ := hs.toWeight
  have h := history_moment (sample hU hG (.const 0)) κ ρ
    (hζ.bounded_ahead hs.signal μ P l ξ) (hζ.lower hq) (hζ.upper hq) o
    (overlap_posterior hζ hs.signal ht hU hM) hc
  have he (a : ℕ) : P.cond q μ l (fun _ => energy κ U G a) ξ =
      ∫ σ, (sample hU hG (.const 0)).moment κ a σ ∂ρ := by
    rw [moment_eq_energy]
    exact cond_eq_posterior hq ((energy_bounded κ hU hG a).integrable _)
  have hv (v : Fin c → I) (y : J) := hs.integral_past (ξ := ξ) hp hl
    (term_bounded hU hG o v y)
  unfold mixedNorm
  simp_rw [he]
  change Real.sqrt (∑ v : Fin c → I, ∑ y,
    P.cond q μ l (fun η σ => ζ η σ * term U G o v y σ) ξ ^ 2) ≤ _
  simp_rw [hv]
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
