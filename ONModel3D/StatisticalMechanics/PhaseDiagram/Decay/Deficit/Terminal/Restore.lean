module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Weight
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Relabel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Exponent

/-! Return from mixed tables to the corrected mean in the original coordinates,
slow/fold.md (7). The mixed estimate and each error are used only on their own slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset Table.Partition Filter MeasureTheory

namespace Mix

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {A C : ℝ} {R r : ℕ} {p : ℤ} {U : Site → SpinConfiguration N → ℝ}
  {E F : (SpinConfiguration N → ℝ) → ℝ}
  {J : Type} [DecidableEq J] [Fintype J] {T B : Finset J}

def cost (r : ℕ) : ℝ := 1000 * (r:ℝ)^(0.29:ℝ)

theorem cost_ge (hr : 1 ≤ r) : 2 ≤ cost r := by
  unfold cost
  linarith [Real.one_le_rpow (show (1:ℝ) ≤ r by exact_mod_cast hr) (by norm_num : (0:ℝ) ≤ 0.29)]

/-- The mixed mean, including the empty product. -/
theorem first (h : Mix i j ν A R r p C E F U) (hr : 1 ≤ r)
    (h₀ : 0 ≤ F (fun _ => 1)) (h₁ : F (fun _ => 1) ≤ 1)
    (hc : Fintype.card J ≤ 2*r) (T : Finset J) :
    Product (space A R r p T)
      (jet F (signalAt i j ν R) (Terminal.mixed (state ν.toMeasure) E (signalAt i j ν R) U T))
      ((r:ℝ)^(0.001*r:ℝ)) (price r (cost r) (C+10) T) := by
  have hrr : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hpos := zero_lt_one.trans_le hrr
  intro B
  rcases B.eq_empty_or_nonempty with rfl | hb
  · let : IsEmpty ↥(∅ : Finset J) := ⟨fun i => notMem_empty _ i.property⟩
    rw [amount,rect_size]
    simp only [jet_empty _ _ _ rfl,size,univ_unique,sum_singleton,Real.sqrt_sq h₀,prod_empty,mul_one]
    exact h₁.trans (Real.one_le_rpow hrr (by positivity))
  let e := B.equivFin.symm
  have hs := h.mixed #B (card_pos.mpr hb) ((card_le_univ B).trans hc) (sub T e)
  rw [amount_area e (f := fun x => F (mixedTable (state ν.toMeasure) E
    (signalAt i j ν R) U (sub T e) x)) (jet_mixed _ _ _ _ _ e),price_prod]
  refine hs.trans ?_
  rw [card_sub,cost,mul_pow,← Real.rpow_mul_natCast hpos.le]
  have h₂ : (2:ℝ)^#B ≤ 1000^#B := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₃ : (r:ℝ)^(0.29 * #B + 0.001 * r + C * #(B ∩ T)) ≤
      (r:ℝ)^(0.29 * #B : ℝ) * (r:ℝ)^(0.001 * r : ℝ) * (r:ℝ)^((C+10)*#(B ∩ T)) := by
    rw [← Real.rpow_add hpos,← Real.rpow_add hpos]
    exact Real.rpow_le_rpow_of_exponent_le hrr (by linarith [Nat.cast_nonneg (α := ℝ) #(B ∩ T)])
  exact (mul_le_mul h₂ h₃ (by positivity) (by positivity)).trans_eq (by ring)

theorem small (h : Mix i j ν A R r p C E F U) (hr : 1 ≤ r)
    {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 2*r) (T : Finset (Fin k))
    (ht : ¬ (T = ∅ ∧ k ≤ 2)) :
    area A R r p T (correction (state ν.toMeasure) E (signalAt i j ν R) U T) ≤
      (r:ℝ)^(-(k:ℝ) + (C+10)*T.card) := by
  have hrr : (1:ℝ) ≤ r := by exact_mod_cast hr
  by_cases h₃ : k ≤ 3
  · rcases T.eq_empty_or_nonempty with rfl | hT
    · have h₂ : ¬ k ≤ 2 := fun h₂ => ht ⟨rfl,h₂⟩
      have : k = 3 := by omega
      subst k
      exact h.three.trans (Real.rpow_le_rpow_of_exponent_le hrr (by norm_num))
    · have ht' : (1:ℝ) ≤ T.card := by exact_mod_cast card_pos.mpr hT
      refine (h.exception k hk h₃ T hT).trans (Real.rpow_le_rpow_of_exponent_le hrr ?_)
      linarith [show (k:ℝ) ≤ 3 by exact_mod_cast h₃]
  · refine (h.high k (by omega) hk' T).trans (Real.rpow_le_rpow_of_exponent_le hrr ?_)
    linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) T.card]

theorem rest (h : Mix i j ν A R r p C E F U) (hr : 1 ≤ r)
    (hc : Fintype.card J ≤ 2*r) (T : Finset J) :
    Product (space A R r p T)
      (leftover Tᶜ 2 (change (state ν.toMeasure) E (signalAt i j ν R) U T)).exp 1
      (price r (cost r) (C+10) T) := by
  refine leftover.product hr (price_nonneg (by linarith [cost_ge hr]) _ _)
    (fun B => (card_le_univ B).trans hc) (fun B hb hB => ?_)
  let e := B.equivFin.symm
  have ht : ¬ (sub T e = ∅ ∧ #B ≤ 2) := by
    rintro ⟨he,hs⟩
    have hbt : B ∩ T = ∅ := card_eq_zero.mp (by rw [← card_sub T e,he,card_empty])
    exact hB ⟨fun i hi => mem_compl.mpr fun ht =>
      notMem_empty _ (hbt ▸ (mem_inter.mpr ⟨hi,ht⟩ : i ∈ B ∩ T)),hs⟩
  have he := h.small hr (card_pos.mpr hb) ((card_le_univ B).trans hc) (sub T e) ht
  rw [amount_area e (f := correction (state ν.toMeasure) E (signalAt i j ν R) U (sub T e))
    (change_eq _ _ _ _ (card_pos.mpr hb) e)]
  rw [card_sub] at he
  exact he.trans (price_lower hr (cost_ge hr) _ _ _)

abbrev simple (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (A : ℝ) (R r : ℕ) (p : ℤ)
    (E : (SpinConfiguration N → ℝ) → ℝ) (U : Site → SpinConfiguration N → ℝ) (b : ℕ)
    (x : Fin b → ↥(zone A R r p False)) : ℝ :=
  correction (state ν.toMeasure) E (signalAt i j ν R) U ∅ fun a => (x a).val

theorem low (h : Mix i j ν A R r p C E F U) (hr : 2 ≤ r)
    (b : ℕ) (hb : 1 ≤ b) (hb' : b ≤ 2) :
    Pure r b (simple i j ν A R r p E U b) (cost r) := by
  have hr' : 1 ≤ r := by omega
  refine ⟨hb,by omega,fun π x =>
    correction_symm _ _ _ _ hb π (fun a => (x a).val),?_⟩
  interval_cases b
  · have h₁ := h.one
    rw [area_square] at h₁
    refine ⟨(r:ℝ)^(0:ℝ),by rw [Real.rpow_zero]; exact h₁,by omega,?_⟩
    exact pure_price (z := 0.29) hr' hb (by omega) (by norm_num)
  · have h₂ := h.two
    rw [area_square] at h₂
    refine ⟨(r:ℝ)^(0.01:ℝ),h₂,fun _ => ⟨0,h.top.mono (pure_op hr (by norm_num))⟩,?_⟩
    exact pure_price (z := 0.29) hr' hb (by omega) (by norm_num)

theorem full (h : Mix i j ν A R r p C E F U) (hr : 2 ≤ r)
    (hf : LinearOn F (signalAt i j ν R)) (h₀ : 0 ≤ F (fun _ => 1)) (h₁ : F (fun _ => 1) ≤ 1)
    (hc : Fintype.card J ≤ 2*r) (T : Finset J) :
    Product (space A R r p T) (jet F (signalAt i j ν R) (raw (state ν.toMeasure) E (signalAt i j ν R)))
      ((r:ℝ)^(0.001*r:ℝ)) (price r (8*cost r) (C+10) T) := by
  let Q := signalAt i j ν R
  let K := change (state ν.toMeasure) E Q U T
  have hr' : 1 ≤ r := by omega
  have hg : 0 ≤ cost r := by linarith [cost_ge hr']
  have hw := price_nonneg (r := r) hg (C+10) T
  have hsmall (b : ℕ) (hb : 1 ≤ b) (hb' : b ≤ 2) :
      Product (space A R r p T) (basic Tᶜ b K).exp 1 (price r (cost r) (C+10) T) := by
    refine (ordinary_change _ _ _ _ hb).product (h.low hr b hb hb')
      (fun B => (card_le_univ B).trans hc) (fun i hi => ?_) hg hw (fun i hi => ?_)
    · simp [space,mem_compl.mp hi]
    · simp [price,mem_compl.mp hi]
  have hh := (h.first hr' h₀ h₁ hc T).mul_four (hsmall 1 le_rfl (by decide))
    (hsmall 2 (by decide) le_rfl) (h.rest hr' hc T) hw (by positivity)
  rw [← exp_split_two,price_scale] at hh
  rwa [jet_change hf _ (Terminal.mixed (state ν.toMeasure) E Q U T)]

/-- Passing from mixed to original coordinates costs at most one hundredth of a
power per slot and a fixed power per exceptional slot. -/
theorem projected :
    ∀ᶠ r : ℕ in atTop, ∀ {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
      {A C : ℝ} {R : ℕ} {p : ℤ} {U : Site → SpinConfiguration N → ℝ}
      {E F : (SpinConfiguration N → ℝ) → ℝ},
      Mix i j ν A R r p C E F U →
      LinearOn F (signalAt i j ν R) → F (fun _ => 1) ≤ 1 → 0 ≤ F (fun _ => 1) →
      Projected i j ν A R r p (C+10) E F := by
  filter_upwards [eventually_ge_atTop 2,
    Screen.late_power 8000 (by norm_num : (0.29:ℝ) < 0.30)] with
    r hr hp N i j ν A C R p U E F h hf h₁ h₀ k _ hk T
  have hrr : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr' := zero_lt_one.trans_le hrr
  have hh := h.full hr hf h₀ h₁ (by simpa using hk) T univ
  let e : Fin k ≃ ↥(univ : Finset (Fin k)) := (Equiv.subtypeUnivEquiv mem_univ).symm
  let Q := signalAt i j ν R
  let f := fun x : Fin k → Site => F (shifted (state ν.toMeasure) Q (fun a => E (Q a)) x)
  have fe : sub T e = T := by ext; simp [e]
  have eq (x : ↥(univ : Finset (Fin k)) → Site) :
      jet F Q (raw (state ν.toMeasure) E Q) univ x = f (x ∘ e) :=
    (jet_raw _ _ _ _ _ _).trans (congrArg F (shifted_equiv _ _ _ _ _).symm)
  rw [amount_area e (f := f) eq,fe,price_prod,univ_inter,card_univ,Fintype.card_fin] at hh
  refine hh.trans ?_
  have hp' : 8 * cost r ≤ (r:ℝ)^(0.30:ℝ) := by unfold cost; linarith
  have hc₀ : 0 ≤ cost r := by unfold cost; positivity
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hp' k) (by positivity)) (by positivity))
  rw [← Real.rpow_mul_natCast hr'.le,← Real.rpow_add hr',← Real.rpow_add hr']
  exact Real.rpow_le_rpow_of_exponent_le hrr (by linarith [Nat.cast_nonneg (α := ℝ) r])

end Mix

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
