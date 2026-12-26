module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Weight

/-! Moving the inserted word at a good profile. All other angular fields are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}

variable [Fintype V] [Fintype E] [Fintype J] [DecidableEq V] [DecidableEq E]
  (h : Lift G X Y i k q m) (hs : 0 < s) (hL : 4 ≤ L) (hp : Positive p)
  (hg : Elevate.Good s L Y p) (ξ : J → XY.Charge (Table V E)) (hb : ∀ j, 0 ≤ b j)
include h hs hL hp hg hb

theorem Lift.coefficient :
    XY.coefficient (Sum.elim (graph G) ξ) (Sum.elim (rates G s p) b) q ≤
      (2 * (m + 1 : ℝ) * L ^ 7) ^ m *
        XY.coefficient (Sum.elim (graph G) ξ)
          (Sum.elim (rates G s (Elevate.change G s L X Y p)) b) (anchor i k) := by
  obtain ⟨l, hm, ha, he⟩ := h.path
  have h₁ : ∀ e, rates G s p e ≤ rates G s (Elevate.change G s L X Y p) e :=
    fun e => Elevate.rate_mono hs hL h.cover hp hg e.1 e.2
  obtain ⟨hl, hl'⟩ := Elevate.inv_cutoff hL
  have hx : L⁻¹ ^ 7 ≤ 2 :=
    (pow_le_one₀ hl.le (hl'.trans (by norm_num))).trans (by norm_num)
  have ht := transport_price (graph G) ξ (rates_nonneg G hs hp) hb h₁
    (pow_pos hl 7) hx q l hm
    (fun e hmem => Elevate.rate_gap hs hL h.cover hp hg e.1.1 (ha e hmem))
  rw [he, inv_pow, div_inv_eq_mul] at ht
  exact ht

theorem Lift.pointwise (hs' : s ≤ 1) :
    weight G s ξ b q p ≤ changePrice G L Y k m *
      (amplitude G (Elevate.change G s L X Y p) i k *
        weight G s ξ b (anchor i k) (Elevate.change G s L X Y p)) := by
  let p' := Elevate.change G s L X Y p
  have hl := Elevate.cutoff_pos hL
  have hp' : Positive p' := Elevate.positive_change G hs hL X Y hp
  have ht := h.coefficient hs hL hp hg ξ hb
  have he := Elevate.rho_le hs hs' hL h.cover hp hg
  have hρ := Elevate.rho_pos G hs p'
  have hn := XY.coefficient_nonneg (Sum.elim (graph G) ξ)
    (sum_nonneg (rates_nonneg G hs hp) hb) q
  refine (mul_le_mul he ht hn ((Elevate.rho_pos G hs p).le.trans he)).trans ?_
  have h₁ := amplitude_floor G s hL Y p h.origin k
  have h₂ := weight_nonneg G hs ξ hb (anchor i k) hp'
  have h₃ := le_mul_of_one_le_left h₂ h₁
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ Real.exp (Elevate.cost G.β * Y.card) * (2 * (m + 1 : ℝ) * L ^ 7) ^ m)
  unfold weight at h₄ ⊢
  unfold changePrice
  simp only [p'] at h₄
  exact le_trans (le_of_eq (by ring)) (h₄.trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
