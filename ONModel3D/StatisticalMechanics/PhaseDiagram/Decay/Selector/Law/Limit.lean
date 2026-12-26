module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law.Reading

/-! First take the finite graph limit for each test and mesh. The bound for the
touching cells, followed by the two scale limits, then yields the upper bound on the
total mass of circles through the reflected regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law

open Finset MeasureTheory Filter
open Polynomial
open Fat
open scoped Classical ENNReal Topology

variable {α : ℝ} {H : ℕ → ℝ} {D b g₀ k : ℕ} {U : Finset Cell}
  {ι : Type} {L : Filter ι} {T : Soup α H D b} {A : ℝ}

/-- Circle laws on finite graphs. The filter `L` takes the torus limit before the
lattice limit. The mesh and scale limits are taken afterwards. -/
structure Circles (T : Soup α H D b) (g₀ : ℕ) (U : Finset Cell) (A : ℝ) (L : Filter ι) where
  read : ∀ k : ℕ, Run → ι → Reading k
  moment : ∀ k (hk : 0 < k), ∀ᶠ t in refineLimit, ∀ d d',
    Tendsto (fun i => (read k t i).moment d d') L (𝓝 (entry T g₀ U hk t d d'))
  mass : ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∀ᶠ t in refineLimit, ∀ᶠ i in L,
    A - ε ≤ (read k t i).law.real Set.univ
  hit : ∀ k : ℕ, 0 < k → ∀ κ ε : ℝ, 0 < κ → κ < 1 → 0 < ε → ∀ᶠ t in refineLimit, ∀ᶠ i in L,
    (read k t i).hit κ ≤ α ^ 2 * (core_square g₀ U).toReal + ε

variable (R : Circles T g₀ U A L)

/-- The polynomial projection estimate passes back to sufficiently large finite graphs. -/
theorem Circles.lower (hb : b ≤ g₀) (hU : U ⊆ half D b g₀)
    (hX : 0 < (core_square g₀ U).toReal) (hk : 0 < k) (P : MvPolynomial (Fin k) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in refineLimit, ∀ᶠ i in L, Lower (α ^ 2 * (core_square g₀ U).toReal) ε
      (R.read k t i).law (R.read k t i).left (R.read k t i).right P := by
  filter_upwards [R.moment k hk, entry_lower T hb hU hX hk P (half_pos hε)] with t ht h1
  have h2 := tendsto_finsetSum P.support fun d _ => tendsto_finsetSum P.support fun d' _ =>
    (ht d d').const_mul (P.coeff d * P.coeff d')
  filter_upwards [h2.eventually (le_mem_nhds (sub_lt_self _ (half_pos hε)))] with i hi
  refine ⟨((R.read k t i).polynomial P).1, ?_⟩
  rw [((R.read k t i).polynomial P).2, Reading.evaluate]
  linarith

theorem Circles.samples (hb : b ≤ g₀) (hU : U ⊆ half D b g₀) (hH : Factorial H) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ k J : ℕ, 0 < k → ∀ᶠ t in refineLimit, ∀ᶠ i in L,
      Sample B J (R.read k t i).law (R.read k t i).left ∧
      Sample B J (R.read k t i).law (R.read k t i).right := by
  obtain ⟨B, hB, h⟩ := growth T hH hb hU
  refine ⟨B, hB, fun k J hk => ?_⟩
  have h1 : ∀ᶠ t in refineLimit, ∀ v : Fin k, ∀ p ∈ range (J + 1),
      entry T g₀ U hk t (Finsupp.single v p) 0 < B ^ (p + 1) * (p.factorial : ℝ) ^ 2 ∧
      entry T g₀ U hk t 0 (Finsupp.single v p) < B ^ (p + 1) * (p.factorial : ℝ) ^ 2 := by
    refine eventually_all.mpr fun v => (eventually_all_finset _).mpr fun p _ => ?_
    exact (h k p _ _ (card_single hk v p).1).and (h k p _ _ (card_single hk v p).2)
  filter_upwards [R.moment k hk, h1] with t ht h2
  have h3 : ∀ᶠ i in L, ∀ v : Fin k, ∀ p ∈ range (J + 1),
      (R.read k t i).moment (Finsupp.single v p) 0 ≤ B ^ (p + 1) * (p.factorial : ℝ) ^ 2 ∧
      (R.read k t i).moment 0 (Finsupp.single v p) ≤ B ^ (p + 1) * (p.factorial : ℝ) ^ 2 := by
    refine eventually_all.mpr fun v => (eventually_all_finset _).mpr fun p hp => ?_
    exact ((ht _ _).eventually (ge_mem_nhds (h2 v p hp).1)).and
      ((ht _ _).eventually (ge_mem_nhds (h2 v p hp).2))
  exact h3.mono fun i hi => (R.read k t i).sample (fun v p hp =>
    hi v p (mem_range.mpr (Nat.lt_succ_of_le hp)))

include R in
/-- Circles through the reflected windows have at most the mass of their magnetic projection. -/
theorem Circles.mass_le [NeBot L] (hb : b ≤ g₀) (hU : U ⊆ half D b g₀)
    (hX : 0 < (core_square g₀ U).toReal) (hH : Factorial H) :
    A ≤ α ^ 2 * (core_square g₀ U).toReal := by
  obtain ⟨B, hB, hs⟩ := R.samples hb hU hH
  refine Law.mass_le hB (by positivity) fun κ η hκ hκ' hη k J hk _ P => ?_
  obtain ⟨t, ht, hm, hu, hl⟩ := ((hs k J hk).and ((R.mass k hk η hη).and
    ((R.hit k hk κ η hκ hκ' hη).and (R.lower hb hU hX hk P hη)))).exists
  obtain ⟨i, hi, h1, h2, h3⟩ := (ht.and (hm.and (hu.and hl))).exists
  let Y := R.read k t i
  exact ⟨Y.Space, Y.measurable, Y.law, Y.finite, Y.left, Y.right, hi.1, hi.2, h1, h2, h3⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law
end
