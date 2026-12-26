module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Eligible

/-! Bound a portion of a rectangular sum with the same retained labels and the
same choice of displacements for the other labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset Cumulant.Count

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D T U : Finset ι} {d : ι → ℕ}
  {x z o : ι → Site} {M K L B : ℝ} {n : ℕ} {X : Finset (ι → Site)} {f : (ι → Site) → ℝ}

/-- An assignment of retained slots and a term controlling the remaining expansion. -/
structure Portion (M L : ℝ) (D : Finset ι) (d : ι → ℕ) (x z : ι → Site)
    (f : (ι → Site) → ℝ) (T U : Finset ι) : Prop where
  select : Chosen M L x z d (active M L D d) T
  rest : U ⊆ D \ T
  term : |mixed D f x z| ≤ 2^#(D \ T) * |mixed T f (shifted x z U) z|

omit [Fintype ι] in
theorem exists_portion (M L : ℝ) (D : Finset ι) (d : ι → ℕ) (x z : ι → Site)
    (f : (ι → Site) → ℝ) : ∃ w ∈ D.powerset ×ˢ D.powerset, Portion M L D d x z f w.1 w.2 := by
  obtain ⟨T,ht⟩ := exists_chosen M L x z d (active M L D d)
  have htd := ht.1.trans (active_sub _)
  obtain ⟨U,hu,he⟩ := mixed_term (f := f) htd x z
  exact ⟨(T,U),mem_product.mpr ⟨mem_powerset.mpr htd,mem_powerset.mpr (hu.trans sdiff_subset)⟩,
    ht,hu,he⟩

/-- The bound is required only on tuples obtained by making allowed choices
of the original two endpoints. In particular a fixed gap to a plane can be
tested before expanding a difference. -/
def OnChoices (M L B : ℝ) (D : Finset ι) (d : ι → ℕ) (x z : ι → Site)
    (f : (ι → Site) → ℝ) : Prop :=
  ∀ T ⊆ D, ∀ U ⊆ D \ T, Retain M L (shifted x z U) (move z T) d T →
    |mixed T f (shifted x z U) (move z T)| ≤
      B * rate T L d (1/4) * fullPrice L (shifted x z U)

theorem Pointwise.onChoices (hp : Pointwise M L B f)
    (ha : ∀ V ⊆ D, Across M L (shifted x z V)) : OnChoices M L B D d x z f :=
  fun _ _ U hU => hp _ _ _ _ (ha U (hU.trans sdiff_subset))

theorem Portion.bound_on (h : Portion M L D d x z f T U)
    (hd : ∀ i ∈ D, 1 ≤ d i) (hz : ∀ i ∈ D, ∀ c, Even (z i c) ∧ |z i c| ≤ (d i:ℤ))
    (hp : OnChoices M L B D d x z f) :
    (mixed D f x z)^2 ≤ (2^Fintype.card ι * B * rate T L d (1/4))^2 * fullPrice L (x+move z U)^2 := by
  have he := hp T (h.select.1.trans (active_sub _)) U h.rest (h.select.retain hd hz h.rest)
  rw [mixed_move,shifted_eq_add] at he
  rw [← sq_abs,← mul_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) (h.term.trans ?_) _
  rw [shifted_eq_add]
  refine (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (card_le_univ _))
    he (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem Portion.bound (h : Portion M L D d x z f T U)
    (hd : ∀ i ∈ D, 1 ≤ d i) (hz : ∀ i ∈ D, ∀ c, Even (z i c) ∧ |z i c| ≤ (d i:ℤ))
    (hp : Pointwise M L B f) (ha : ∀ V ⊆ D, Across M L (shifted x z V)) :
    (mixed D f x z)^2 ≤ (2^Fintype.card ι * B * rate T L d (1/4))^2 * fullPrice L (x+move z U)^2 :=
  h.bound_on hd hz (hp.onChoices ha)

omit [DecidableEq ι] [Fintype ι] in
theorem rate_square (hL : 0 < L) (hd : ∀ i ∈ D, 1 ≤ d i ∧ 1 ≤ L/d i) :
    rate D L d (1/4)^2 ≤ rate D L d (1/16000000) := by
  rw [← Real.rpow_natCast _ 2, rate_rpow hL (fun i hi => (hd i hi).1)]
  exact rate_anti (fun i hi => (hd i hi).2) (by norm_num)

variable {F : (ι → Site) → (ι → Site) → ℝ}

/-- The scalar test `F x` may depend on the whole tuple. -/
theorem portion_on (h : Budget K n) (hr : 1 ≤ Fintype.card ι) (hr' : Fintype.card ι ≤ n)
    (hL : 1 ≤ L) (hd : ∀ i ∈ D, 1 ≤ d i ∧ 1 ≤ L/d i)
    (hz : ∀ i ∈ D, ∀ c, Even (z i c) ∧ |z i c| ≤ (d i:ℤ))
    (hx : ∀ x ∈ X, ∀ i c, |(x i c:ℝ) - o i c| ≤ K*L)
    (hp : ∀ x ∈ X, OnChoices ((n:ℝ)^20) L B D d x z (F x))
    (hc : ∀ x ∈ X, Portion ((n:ℝ)^20) L D d x z (F x) T U) :
    ∑ x ∈ X, (mixed D (F x) x z)^2 ≤ (2^Fintype.card ι * B)^2 *
      ((n:ℝ)^(209*Fintype.card ι) * L^(3*Fintype.card ι)) *
        rate (active ((n:ℝ)^20) L D d) L d (1/16000000) := by
  let A := active ((n:ℝ)^20) L D d
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hr₀ := rate_nonneg (D := A) (d := d) (θ := 1/16000000) hl.le
  rcases X.eq_empty_or_nonempty with he | ⟨x,hx'⟩
  · rw [he,sum_empty]; positivity
  have ht : T ⊆ A := (hc x hx').select.1
  have had : A ⊆ D := active_sub _
  have h₁ := h.restrict hr hr' hL (D := A \ T)
    (fun i hi => hd i (had (mem_sdiff.mp hi).1)) hx (fun y hy => (hc y hy).select.2.2) (move z U)
  refine (sum_le_sum (fun y hy => (hc y hy).bound_on (fun i hi => (hd i hi).1)
    hz (hp y hy))).trans ?_
  rw [← mul_sum, mul_pow (2^Fintype.card ι * B)]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  have hr₁ := rate_nonneg (D := A \ T) (d := d) (θ := 1/16000000) hl.le
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rate_square hl (fun i hi => hd i (had (ht hi)))) (by positivity)) (by positivity)).trans_eq ?_
  rw [← rate_sdiff ht]
  ring

theorem portion_sum (h : Budget K n) (hr : 1 ≤ Fintype.card ι) (hr' : Fintype.card ι ≤ n)
    (hL : 1 ≤ L) (hd : ∀ i ∈ D, 1 ≤ d i ∧ 1 ≤ L/d i)
    (hz : ∀ i ∈ D, ∀ c, Even (z i c) ∧ |z i c| ≤ (d i:ℤ))
    (hx : ∀ x ∈ X, ∀ i c, |(x i c:ℝ) - o i c| ≤ K*L)
    (hp : ∀ x ∈ X, Pointwise ((n:ℝ)^20) L B (F x))
    (ha : ∀ x ∈ X, ∀ V ⊆ D, Across ((n:ℝ)^20) L (shifted x z V))
    (hc : ∀ x ∈ X, Portion ((n:ℝ)^20) L D d x z (F x) T U) :
    ∑ x ∈ X, (mixed D (F x) x z)^2 ≤ (2^Fintype.card ι * B)^2 *
      ((n:ℝ)^(209*Fintype.card ι) * L^(3*Fintype.card ι)) *
        rate (active ((n:ℝ)^20) L D d) L d (1/16000000) :=
  portion_on h hr hr' hL hd hz hx (fun x h => (hp x h).onChoices (ha x h)) hc

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
