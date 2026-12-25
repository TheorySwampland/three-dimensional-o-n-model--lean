module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity.Twin
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Order

/-! The comparison of two fields for a pure state of two copies of the slots, with an error
controlled by the deviation of the two masses from the prescribed ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity

open Finset FixedCenter.Large.Wick Stiffness.Predict
open scoped ComplexConjugate


variable {τ κ : Type} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]

theorem avg_pair {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X] {a b : ι}
    (hab : a ≠ b) (g : X → X → ℝ) :
    avg (fun σ : ι → X => g (σ a) (σ b)) = avg fun s => avg fun s' => g s s' := by
  rw [← avg_update a]
  refine congrArg avg (funext fun s => ?_)
  simp only [Function.update_self, Function.update_of_ne hab.symm]
  exact avg_eval b (g s)

omit [Fintype τ] in
theorem paths_nonneg {C : τ → τ → ℝ} {u : τ → ℝ} {φ : Finset τ → ℝ} (hC : ∀ a b, 0 ≤ C a b)
    (hu : ∀ a, 0 ≤ u a) (h : ∀ T, 0 ≤ φ T) (T : Finset τ) : 0 ≤ paths C u φ T := by
  have h0 := paths_mono hC hu h T
  have h1 := paths_add (C := C) (u := u) (φ := φ) (ψ := φ) T 0 0
  simp only [zero_mul, add_zero] at h1
  exact h1.symm.le.trans h0

/-- The estimate for a state without cross weight. -/
theorem excess_pure_le {u : τ → ℝ} (hu : ∀ a, 0 ≤ u a) {e : κ → ℝ} (he : ∑ k, e k ^ 2 = 1) {t c : ℝ}
    (ht : 0 ≤ t) (hc : 0 < c) {r : Finset τ → ℝ} (hr : ∀ T, 0 < r T) {q : τ → τ → ℝ}
    (hq0 : ∀ a b, 0 ≤ q a b) {K : ℝ} (hK : 0 ≤ K) (u₀ : τ ⊕ τ → κ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 0 < k → ∀ (β : τ ⊕ τ → κ → ℂ) (D : τ ⊕ τ → τ ⊕ τ → κ → κ → ℂ),
      IsTwin u e t β D → Fits (reading univ u₀) (fun s s' => q (base s) (base s')) K D (fun _ _ => 0) →
        excess₂ q u e r c t (state (reading univ u₀) β D fun _ _ _ => 0) ≤
          1 / k ^ 3 * defect₂ c (state (reading univ u₀) β D fun _ _ _ => 0) ^ 2 +
            k * C * FixedCenter.Large.Wick.gauge (coordinate β) := by
  set N := Fintype.card (τ ⊕ τ) with hN
  let K' := ((Fintype.card κ : ℝ) * 1) ^ 2 * K
  have hK' : 0 ≤ K' := by positivity
  obtain ⟨c₂, hc₂, hpow⟩ := size_pow_le_gauge (κ := ((τ ⊕ τ) × κ) ⊕ ((τ ⊕ τ) × κ)) (1 + N * K')
    (by positivity) (N * 2)
  let U := (∑ a, u a) * ∑ k, |e k|
  have hU : 0 ≤ U := mul_nonneg (sum_nonneg fun a _ => hu a) (sum_nonneg fun _ _ => abs_nonneg _)
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  refine ⟨(c ^ 2 + ((1 + c⁻¹) * U) ^ 2) * c₂, by positivity, fun k hk β D hT hF => ?_⟩
  let s := ∑ t, |coordinate β t|
  have hs : 0 ≤ s := sum_nonneg fun _ _ => abs_nonneg _
  let B := (1 + N * K' + s) ^ N
  have h0 : 0 ≤ N * K' := by positivity
  have hB1 : 1 ≤ B := one_le_pow₀ (by linarith)
  have hB2 : B ^ 2 ≤ c₂ * FixedCenter.Large.Wick.gauge (coordinate β) := by
    simp only [B]
    rw [← pow_mul]
    exact hpow _
  have hval (f : τ ↪ τ ⊕ τ) (T : Finset τ) (α : τ → κ → ℤˣ) (σ : τ ⊕ τ → κ → ℤˣ)
      (hσ : (fun a => σ (f a)) = α) :
      ‖value (fun a => β (f a)) (fun a b => D (f a) (f b)) T α‖ ≤ B := by
    rw [← hσ, ← polynomial_embed hF.symm u₀]
    have hη : ∀ a l, ‖fill univ σ (lifted u₀) a l‖ ≤ 1 := fun a l => by simp [fill, abs_sign]
    refine (norm_matching_le (N := N) (B := s) (M := K') (D := 1 + N * K' + s) hK' (fun a => ?_)
      (fun a b => norm_lift_le zero_le_one hη fun k l => by simpa using hF.entry a b k l)
      (by linarith) (by linarith) _ (card_le_univ _)).trans
        (pow_le_pow_right₀ (by linarith) (card_le_univ _))
    have := norm_pull_le (β := β) zero_le_one hη a
    rwa [one_mul] at this
  let β₁ : τ → κ → ℂ := fun a => β (.inl a)
  let β₀ : τ → κ → ℂ := fun a => β (.inr a)
  let E : τ → τ → κ → κ → ℂ := fun a b => D (.inl a) (.inl b)
  have hE : (fun a b => D (.inr a) (.inr b)) = E := by
    funext a b k l
    exact (hT.2 a b k l).symm
  have v1 (T : Finset τ) (α) : ‖value β₁ E T α‖ ≤ B :=
    hval Function.Embedding.inl T α (Sum.elim α α) rfl
  have v0 (T : Finset τ) (α) : ‖value β₀ E T α‖ ≤ B := by
    have := hval Function.Embedding.inr T α (Sum.elim α α) rfl
    change ‖value β₀ (fun a b => D (.inr a) (.inr b)) T α‖ ≤ B at this
    rwa [hE] at this
  have m1 (T : Finset τ) : mass Function.Embedding.inl T (state (reading univ u₀) β D fun _ _ _ => 0) =
      energy β₁ E T := mass_state hF.symm u₀ _ avg_inl T
  have m0 (T : Finset τ) : mass Function.Embedding.inr T (state (reading univ u₀) β D fun _ _ _ => 0) =
      energy β₀ E T := by
    have := mass_state (β := β) hF.symm u₀ Function.Embedding.inr avg_inr T
    change _ = energy β₀ (fun a b => D (.inr a) (.inr b)) T at this
    rwa [hE] at this
  have w1 : lead Function.Embedding.inl u e (state (reading univ u₀) β D fun _ _ _ => 0) =
      work β₁ E u e := lead_state hF.symm u₀ _ avg_inl u e
  have w0 : lead Function.Embedding.inr u e (state (reading univ u₀) β D fun _ _ _ => 0) =
      work β₀ E u e := by
    have := lead_state (β := β) hF.symm u₀ Function.Embedding.inr avg_inr u e
    change _ = work β₀ (fun a b => D (.inr a) (.inr b)) u e at this
    rwa [hE] at this
  have key := spin_le (β := β₁) (β' := β₀) (D := E) (q := q) (u := u) (e := e) (t := t)
    (fun a b k l => hF.symm _ _ _ _) hq0 (fun a b hab => by
      have h1 := hF.mean (.inl a) (.inl b) (fun h => hab (Sum.inl.inj h))
      rw [mul_zero, add_zero, rms] at h1
      have h2 := (Real.sqrt_le_left (hq0 a b)).mp h1
      refine le_trans (le_of_eq ?_) h2
      rw [← avg_pair (ι := τ ⊕ τ) (a := .inl a) (b := .inl b) (fun h => hab (Sum.inl.inj h))]
      refine congrArg avg (funext fun σ => ?_)
      simp [lift, lifted, reading, E]) hu he ht hT.1
  set x := √(energy β₁ E univ)
  set y := √(energy β₀ E univ)
  have hx : x ^ 2 = energy β₁ E univ := Real.sq_sqrt (energy_nonneg _ _ _)
  have hy : y ^ 2 = energy β₀ E univ := Real.sq_sqrt (energy_nonneg _ _ _)
  let P := paths q u (fun T => (r T / 2) * energy β₁ E T + ((r T)⁻¹ / 2) * energy β₀ E T) univ
  have hmono : paths q u (fun T => √(energy β₁ E T * energy β₀ E T)) univ ≤ P := by
    refine paths_mono hq0 hu (fun T => ?_) univ
    have h1 := energy_nonneg β₁ E T
    have h2 := energy_nonneg β₀ E T
    have hrT := hr T
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h3 : (r T / 2 * energy β₁ E T + (r T)⁻¹ / 2 * energy β₀ E T) ^ 2 -
        energy β₁ E T * energy β₀ E T =
        (r T / 2 * energy β₁ E T - (r T)⁻¹ / 2 * energy β₀ E T) ^ 2 := by
      field_simp
      ring
    linarith [sq_nonneg (r T / 2 * energy β₁ E T - (r T)⁻¹ / 2 * energy β₀ E T)]
  have hP : 0 ≤ P := (paths_nonneg hq0 hu (fun _ => Real.sqrt_nonneg _) univ).trans hmono
  have hG : 0 ≤ U * B := mul_nonneg hU (zero_le_one.trans hB1)
  have hkey : y ^ 2 * work β₁ E u e - x ^ 2 * work β₀ E u e ≤ x * y * (t * P) := by
    rw [hx, hy]
    exact key.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono ht)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have h1 := ratio_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hc hG (mul_nonneg ht hP)
    (abs_work_le hG (norm_change_le hu v1)) (abs_work_le hG (norm_change_le hu v0)) hkey
  have h2 := residue_error (a := x) (b := y) (Z := (1 + c⁻¹) * (U * B)) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) hc hk
  have e1 : excess₂ q u e r c t (state (reading univ u₀) β D fun _ _ _ => 0) =
      c * work β₁ E u e - c⁻¹ * work β₀ E u e - t * P := by
    simp only [excess₂, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, w1, w0,
      smul_eq_mul]
    congr 2
    change paths q u _ univ = _
    congr 1
    funext T
    simp only [LinearMap.pi_apply, LinearMap.add_apply, LinearMap.smul_apply, m1, m0, smul_eq_mul]
  have e2 : defect₂ c (state (reading univ u₀) β D fun _ _ _ => 0) = c * x ^ 2 - c⁻¹ * y ^ 2 := by
    simp only [defect₂, LinearMap.sub_apply, LinearMap.smul_apply, m1, m0, smul_eq_mul, hx, hy]
  rw [e1, e2]
  have h3 : c ^ 2 + ((1 + c⁻¹) * (U * B)) ^ 2 ≤ (c ^ 2 + ((1 + c⁻¹) * U) ^ 2) * c₂ *
      FixedCenter.Large.Wick.gauge (coordinate β) := by
    have h4 : c ^ 2 ≤ c ^ 2 * B ^ 2 := le_mul_of_one_le_right (sq_nonneg c) (one_le_pow₀ hB1)
    calc _ ≤ c ^ 2 * B ^ 2 + ((1 + c⁻¹) * U) ^ 2 * B ^ 2 := by
          rw [show ((1 + c⁻¹) * (U * B)) ^ 2 = ((1 + c⁻¹) * U) ^ 2 * B ^ 2 by ring]
          exact add_le_add h4 le_rfl
      _ = (c ^ 2 + ((1 + c⁻¹) * U) ^ 2) * B ^ 2 := by ring
      _ ≤ (c ^ 2 + ((1 + c⁻¹) * U) ^ 2) * (c₂ * FixedCenter.Large.Wick.gauge (coordinate β)) :=
          mul_le_mul_of_nonneg_left hB2 (by positivity)
      _ = _ := by ring
  have h5 := mul_le_mul_of_nonneg_left h3 hk.le
  rw [← mul_assoc] at h5
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity
end
