module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center.Pure

/-! Direct estimates for the adjustment blocks not covered by a pure exponential.
A marked or exceptional low block consumes a fixed polynomial cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center

open Finset MeasureTheory Table.Partition

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {s w A M u γ g : ℝ} {R r : ℕ} {p t : ℤ}
  {E H F : (SpinConfiguration N → ℝ) → ℝ} {J : Type} [DecidableEq J] [Fintype J]
  {X : J → Finset Site} {T B : Finset J} {e : J}
  (h : Input i j ν s w A M R r p E H F)
  (x : Range (slab s w R) A R r p X T e t u)

include h x

theorem rest_low (hγ : γ ≤ 1/8) (hg : 2 ≤ g) (hb : B.Nonempty)
    (h₃ : #B ≤ 3) (hn : ¬ B ⊆ ordinary T e) :
    amount X (adjustment (state ν.toMeasure) E H (signalAt i j ν R)) B ≤
      ∏ a ∈ B, rates r M g T e u γ a / (2*r) := by
  obtain ⟨a,t',hu,hu',hi⟩ := x.local_mark hb
  have h₁ := h.bands ↥B (by simpa using h₃) (fun a => X a.val)
    (fun _ => x.forward _) t' _ hu hu' a hi
  have hR : 1 ≤ R := (by norm_num : 1 ≤ 16).trans h.region.radius
  have hu₀ := (by positivity : (0:ℝ) < 1/R).trans_le hu
  have he := paid h.prior.positive h₃ hn
  have hr := h.region.order'
  rw [amount,adjustment_small h₃,Pi.neg_def,Correction.rect_neg]
  refine h₁.1.trans (le_trans ?_ (rates_lower h.region.order hg x.nonneg))
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hr (by linarith))
    (Real.rpow_le_rpow_of_exponent_ge hu₀ hu' hγ) (by positivity) (by positivity)

omit [Fintype J] in
theorem rest_high (hγ : γ ≤ 1/8) (hg : 2 ≤ g) (h₄ : 4 ≤ #B) (hc : #B ≤ 2*r) :
    amount X (adjustment (state ν.toMeasure) E H (signalAt i j ν R)) B ≤
      ∏ a ∈ B, rates r M g T e u γ a / (2*r) := by
  have hf : Fits (slab s w R) A R r p (fun a : ↥B => X a.val) (localT B T) :=
    portion_fits (x.local_positions (B := B))
  have hh : 4 ≤ Fintype.card ↥B := by simpa using h₄
  have hc' : Fintype.card ↥B ≤ 2*r := by simpa using hc
  have ht : (#(localT B T):ℝ) ≤ #(B ∩ insert e T) := by exact_mod_cast local_count e
  have hM := h.prior.positive
  have hr := h.region.order'
  rw [amount,adjustment_high h₄]
  refine le_trans ?_ (rates_lower h.region.order hg x.nonneg)
  by_cases he : e ∈ B
  · rw [shade,ite_eq_left he]
    have hi : (1:ℝ) ≤ #(B ∩ insert e T) := by
      exact_mod_cast (card_pos.mpr ⟨e,mem_inter.mpr ⟨he,mem_insert_self _ _⟩⟩ :
        1 ≤ #(B ∩ insert e T))
    have h₁ := h.prior.band h.region h.state hh hc' hf x.nonneg ⟨e,he⟩ x.level
    have hu₀ := x.positive ((by norm_num : 1 ≤ 16).trans h.region.radius)
    rw [Fintype.card_coe,Real.sqrt_eq_rpow] at h₁
    refine h₁.trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hr ?_)
      (Real.rpow_le_rpow_of_exponent_ge hu₀ x.upper (by linarith)) (by positivity) (by positivity))
    unfold pay
    nlinarith [Nat.cast_nonneg (α := ℝ) #B]
  · rw [shade,ite_eq_right he,Real.one_rpow,mul_one]
    have h₁ := h.prior.square h.region h.state hh hc' hf
    rw [Fintype.card_coe] at h₁
    refine h₁.trans (Real.rpow_le_rpow_of_exponent_le hr ?_)
    unfold pay
    nlinarith [Nat.cast_nonneg (α := ℝ) #B,Nat.cast_nonneg (α := ℝ) #(B ∩ insert e T)]

theorem rest (hγ : γ ≤ 1/8) (hg : 2 ≤ g) (hc : Fintype.card J ≤ 2*r) :
    Product X (leftover (ordinary T e) 3
      (adjustment (state ν.toMeasure) E H (signalAt i j ν R))).exp 1 (rates r M g T e u γ) := by
  refine leftover.product h.region.order (rates_nonneg x.nonneg (by linarith))
    (fun B => (card_le_univ _).trans hc) fun B hb hn => ?_
  by_cases h₃ : #B ≤ 3
  · exact rest_low h x hγ hg hb h₃ (fun ht => hn ⟨ht,h₃⟩)
  · exact rest_high h x hγ hg (by omega) ((card_le_univ _).trans hc)


theorem adjustment_product (hγ : γ ≤ 1/8) (hc : Fintype.card J ≤ 2*r)
    (hx : ∀ a ∈ ordinary T e, X a = core (slab s w R) A R r p) :
    Product X (adjustment (state ν.toMeasure) E H (signalAt i j ν R)).exp 1
      (rates r M (8*cost r) T e u γ) := by
  let K := adjustment (J := J) (state ν.toMeasure) E H (signalAt i j ν R)
  let z := rates r M (cost r) T e u γ
  have hg := cost_ge h.region.order
  have hw : ∀ a, 0 ≤ z a := rates_nonneg x.nonneg (by linarith)
  have hr : 4 ≤ r := (by norm_num : 4 ≤ 216).trans h.region.large
  have hh (b : ℕ) (hb : 1 ≤ b) (hb' : b ≤ 3) :
      Product X (basic (ordinary T e) b K).exp 1 z := by
    exact (adjustment_copies hb hb').product (pure hr hb hb' h.ordinary)
      (fun B => (card_le_univ B).trans hc) hx (by linarith) hw
      (fun a ha => (rates_eq ha).ge)
  have he := (hh 1 le_rfl (by decide)).mul_four (hh 2 (by decide) (by decide))
    (hh 3 (by decide) le_rfl) (rest h x hγ hg hc) hw zero_le_one
  unfold z at he
  rw [← exp_split_three,rates_mul] at he
  exact he


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center
end
