module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed.Fiber
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price.Sum

/-! Narrow blocks gain the volume ratio in one coarse coordinate. The square sum of the
wide-block price needs only the unrestricted fiber count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed

open Finset

open Cumulant.Count (fullPrice)

variable {ι β : Type} [DecidableEq β] {X : Finset (ι → Site)}
  {C : Finset ι} {p : (ι → Site) → β} {L d : ℝ}

/-- Count a coarse position relative to another center. This applies even when all
positions in the block are coarse. -/
theorem Fixed.card_narrow [DecidableEq ι] (h : Fixed X p C) (hL : 1 ≤ L) (hd : 1 ≤ d)
    {o : ι → Site} (hx : ∀ x ∈ X, ∀ i ∈ C, ∀ c, |(x i c : ℝ) - o i c| ≤ L)
    {a b : ι} (ha : a ∈ C) (hab : a ≠ b)
    (he : ∀ x ∈ X, ∀ c, |(x a c : ℝ) - x b c| ≤ d) (v : β) :
    (#{x ∈ X | p x = v}:ℝ) ≤ (3*L)^(3*#C) * (d/L)^3 := by
  let F := fun (x : ι → Site) i => x i - if i = a then x b else o i
  let r := fun i => if i = a then d else L
  have hr (i) (_ : i ∈ C) : 1 ≤ r i := by unfold r; split <;> assumption
  have hF (x) (hx' : x ∈ X) (i) (hi : i ∈ C) (c) : |(F x i c : ℝ)| ≤ r i := by
    by_cases hi' : i = a
    · subst i
      simpa [r,F] using he x hx' c
    · simpa [r,F,hi'] using hx x hx' i hi c
  have hi (x) (hx' : x ∈ X) (y) (hy : y ∈ X) (e : p x = p y)
      (hf : ∀ i ∈ C, F x i = F y i) : x = y := by
    have h₁ (i) (hi : i ≠ a) : x i = y i := by
      by_cases hc : i ∈ C
      · simpa [F,hi] using hf i hc
      · exact h x hx' y hy e i hc
    funext i
    by_cases hi : i = a
    · subst i
      simpa [F,h₁ b hab.symm] using hf a ha
    · exact h₁ i hi
  refine (card_fiber hr hF hi v).trans_eq ?_
  rw [← mul_prod_erase C _ ha, prod_congr rfl fun i hi => by
    show (3 * r i)^3 = (3 * L)^3
    simp [r, ne_of_mem_erase hi], prod_const, card_erase_of_mem ha]
  have hl := zero_lt_one.trans_le hL
  rw [pow_mul, show #C = #C - 1 + 1 by have := card_pos.2 ⟨a,ha⟩; omega,
    Nat.add_sub_cancel, pow_succ, show r a = d by simp [r]]
  field_simp
  exact (pow_succ' _ _).symm

/-- A bound on the mixed norm squared of one price, with a different center per label. -/
theorem price_mass {K : ℝ} (hk : 1 ≤ K) :
    ∃ B ≥ (1:ℝ), ∀ n : ℕ, 1 ≤ n → ∀ L : ℝ, 1 ≤ L → ∀ (ι β : Type) [Fintype ι] [DecidableEq β],
      Fintype.card ι ≤ n → ∀ (X : Finset (ι → Site)) (o : ι → Site) (p : (ι → Site) → β)
        (C : Finset ι), Fixed X p C → (∀ x ∈ X, ∀ i c, |(x i c : ℝ) - o i c| ≤ K*L) →
          mass X p (fullPrice L) ^ 2 ≤ (3*(K*L))^(3*#C) *
            ((B*n)^(6*Fintype.card ι) * L^(3*Fintype.card ι)) := by
  obtain ⟨B,hB,h⟩ := Price.square_sum hk
  refine ⟨B,hB,fun n hn L hL ι β _ _ hd X o p C hf hx => ?_⟩
  have h₁ := one_le_mul_of_one_le_of_one_le hk hL
  exact (mass_sq_le _ fun v _ => hf.card h₁ (o := o) (fun x h i _ => hx x h i) v).trans
    (mul_le_mul_of_nonneg_left (h n hn L hL ι hd o X hx) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed
end
