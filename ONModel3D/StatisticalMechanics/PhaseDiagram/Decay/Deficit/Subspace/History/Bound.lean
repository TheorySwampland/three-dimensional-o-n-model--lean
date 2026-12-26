module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.History.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.History.Event
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Power

/-! From zero-field energy estimates to one exceptional event for all suborders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Filter MeasureTheory ProbabilityTheory Finset Report Table.Moment

variable {V Ω I : Type} {p : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {K l b r : ℕ} {P : Protocol V K} {q : V → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ζ : Record K → Ω → ℝ} {κ : Kernel Ω Ω} [IsMarkovKernel κ] [Fintype I]
    {U : I → Ω → ℝ}

/-- One table for each fine order and each set of exceptional slots. -/
abbrev Family (Ω : Type) (J : ∀ f : ℕ, Finset (Fin f) → Type) :=
  ∀ (f : ℕ) (T : Finset (Fin f)), J f T → Ω → ℝ

variable {J : ∀ f : ℕ, Finset (Fin f) → Type} [∀ f T, Fintype (J f T)]
    {G : Family Ω J} {C : ℝ}

/-- The zero-field input in slow/subspace.md (3), after summing the bands and layers.
The prior here is the zero-field state itself. -/
def Average (μ : Measure Ω) (κ : Kernel Ω Ω) (U : I → Ω → ℝ) (G : Family Ω J)
    (r : ℕ) (C : ℝ) : Prop :=
  ∀ f ≤ 2*r, ∀ T : Finset (Fin f), ∀ a ≤ 2*r,
    Real.sqrt (∫ σ, energy κ U (G f T) a σ ∂μ) ≤ (r:ℝ)^score r a f (C * T.card) 0.0005

/-- The estimate after screening. The Hilbert--Schmidt sum for each fine slot
runs over the full set of its allowed sites. -/
def Mixed (U : I → Ω → ℝ) (G : Family Ω J) (E F : (Ω → ℝ) → ℝ)
    (r : ℕ) (C : ℝ) : Prop :=
  ∀ f ≤ 2*r, ∀ T : Finset (Fin f), ∀ c ≤ 2*r,
    mixedNorm U (G f T) E F c ≤ (r:ℝ)^(0.29 * ((c:ℝ)+f) + 0.001*r + C * T.card)

theorem Average.one (h : Average μ κ U G r C) (hr : 1 ≤ r)
    (hU : ∀ i, Bounded (U i)) (hG : ∀ f ≤ 2*r, ∀ T y, Bounded (G f T y))
    (P : Protocol V K) (hq : Regular q μ) (f : ℕ) (hf : f ≤ 2*r) (T : Finset (Fin f))
    (a : ℕ) (ha : a ≤ 2*r) :
    Outside P q μ ((r:ℝ)^(-(0.0002:ℝ)*r)) fun ξ => ∀ l ≤ K,
      Real.sqrt (P.cond q μ l (fun _ => energy κ U (G f T) a) ξ) ≤
        (r:ℝ)^score r a f (C * T.card) 0.0006 := by
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hh := (Real.sqrt_le_iff.mp (h f hf T a ha)).2
  have he : ∫ σ, energy κ U (G f T) a σ ∂μ ≤
      ((r:ℝ)^score r a f (C * T.card) 0.0006)^2 * (r:ℝ)^(-(0.0002:ℝ)*r) := by
    refine hh.trans_eq ?_
    rw [← Real.rpow_mul_natCast hr'.le, ← Real.rpow_mul_natCast hr'.le,
      ← Real.rpow_add hr']
    congr 1
    unfold score
    push_cast
    ring
  exact (Outside.maximal P hq (energy_nonneg κ U (G f T) a)
    ((energy_bounded κ hU (hG f hf T) a).integrable _) (by positivity) he).imp
      fun ξ hξ l hl => Real.sqrt_le_iff.mpr ⟨by positivity, hξ l hl⟩

theorem Average.all (h : Average μ κ U G r C) (hr : 1 ≤ r)
    (hU : ∀ i, Bounded (U i)) (hG : ∀ f ≤ 2*r, ∀ T y, Bounded (G f T y))
    (P : Protocol V K) (hq : Regular q μ) :
    Outside P q μ (36^r * (r:ℝ)^(-(0.0002:ℝ)*r)) fun ξ =>
      ∀ f ≤ 2*r, ∀ T : Finset (Fin f), ∀ a ≤ 2*r, ∀ l ≤ K,
        Real.sqrt (P.cond q μ l (fun _ => energy κ U (G f T) a) ξ) ≤
          (r:ℝ)^score r a f (C * T.card) 0.0006 := by
  let W (f : ℕ) (T : Finset (Fin f)) (a : ℕ) (ξ : Record K) :=
    ∀ l ≤ K, Real.sqrt (P.cond q μ l (fun _ => energy κ U (G f T) a) ξ) ≤
      (r:ℝ)^score r a f (C * T.card) 0.0006
  have one (f) (hf : f ∈ range (2*r+1)) (T : Finset (Fin f)) :=
    Outside.uniform (s := range (2*r+1)) (F := W f T) hq fun a ha =>
      h.one hr hU hG P hq f (Nat.lt_succ_iff.mp (mem_range.mp hf)) T a
        (Nat.lt_succ_iff.mp (mem_range.mp ha))
  have two (f) (hf : f ∈ range (2*r+1)) :
      Outside P q μ (4^r * (#(range (2*r+1)) * (r:ℝ)^(-(0.0002:ℝ)*r)))
        (fun ξ => ∀ T, ∀ a ∈ range (2*r+1), W f T a ξ) := by
    have hn : #(univ : Finset (Finset (Fin f))) ≤ 4^r := by
      rw [card_univ, Fintype.card_finset, Fintype.card_fin, show 4 = 2^2 by decide, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp (mem_range.mp hf))
    refine (Outside.uniform (s := univ)
      (F := fun T ξ => ∀ a ∈ range (2*r+1), W f T a ξ) hq fun T _ => one f hf T).mono
        ?_ (fun ξ hξ T => hξ T (mem_univ _))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  refine (Outside.uniform (s := range (2*r+1))
    (F := fun f ξ => ∀ T, ∀ a ∈ range (2*r+1), W f T a ξ) hq two).mono ?_
      fun ξ hξ f hf T a ha => hξ f (mem_range.mpr (Nat.lt_succ_iff.mpr hf)) T a
        (mem_range.mpr (Nat.lt_succ_iff.mpr ha))
  rw [card_range, ← mul_assoc, ← mul_assoc]
  have h₁ : ((2*r+1:ℕ):ℝ) ≤ 3^r := by exact_mod_cast range_le r
  refine mul_le_mul_of_nonneg_right ((mul_le_mul (mul_le_mul_of_nonneg_right h₁
    (by positivity : (0:ℝ) ≤ 4^r)) h₁ (by positivity) (by positivity)).trans_eq ?_) (by positivity)
  rw [← mul_pow, ← mul_pow]
  norm_num

/-- Simultaneous transfer for all lower orders on a short segment, with
arbitrarily large polynomial saving in the exceptional probability. -/
theorem transfer (B : ℝ) :
    ∀ᶠ r : ℕ in atTop, ∀ {V Ω I : Type} {p : MeasurableSpace Ω} [MeasurableSpace Ω]
      {K b : ℕ} {P : Protocol V K} {q : V → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
      {ζ : Record K → Ω → ℝ} {κ : Kernel Ω Ω} [IsMarkovKernel κ] [Fintype I]
      {J : ∀ f : ℕ, Finset (Fin f) → Type} [∀ f T, Fintype (J f T)]
      {U : I → Ω → ℝ} {G : Family Ω J} {C : ℝ},
      Average μ κ U G r C → (∀ i, Bounded (U i)) →
      (∀ f ≤ 2*r, ∀ T y, Bounded (G f T y)) →
      Screened P q p b ζ → Screen.Past p μ κ →
      ∀ (M : I → Ω → ℝ), (∀ i, M i =ᵐ[μ] fun σ => ∫ τ, U i τ ∂κ σ) →
      Outside P q μ ((r:ℝ)^(-B)) fun ξ => ∀ l ≤ b,
        OverlapTest P q μ ζ l ξ M (fun i => P.cond q μ l (fun _ => U i) ξ) r →
        Mixed U G (fun H => P.cond q μ l (fun _ => H) ξ)
          (fun H => P.cond q μ l (fun η σ => ζ η σ * H σ) ξ) r C := by
  filter_upwards [eventually_ge_atTop 1, score_sum,
    exp_tail 36 B (by norm_num) (by norm_num : (0:ℝ) < 0.0002)] with
      r hr hsum ht V Ω I p _ K b P q μ _ ζ κ _ _ J _ U G C h hU hG hs hp M hM
  refine (h.all hr hU hG P (hs.signal.regular μ)).mono ht
    fun ξ hξ l hl hT f hf T c hc => ?_
  refine (history hs hp hl hU (hG f hf T) hM hT hc).trans
    (le_trans ?_ (hsum c f hc (C*T.card)))
  exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
    (hξ f hf T a ((Nat.lt_succ_iff.mp (mem_range.mp ha)).trans hc) l (hl.trans hs.stop))
    (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
