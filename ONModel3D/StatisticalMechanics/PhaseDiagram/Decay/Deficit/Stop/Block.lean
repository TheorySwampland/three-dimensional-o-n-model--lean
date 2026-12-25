module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Dominate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Noise

/-! The matrix side for one label, positive/controller.md (5): the current tables and the losses
are bounded in moments by the start, the noise and the drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Finset Matrix

variable {n X : Type} {e : n → ℕ} {c : n → ℝ} {p : n → X}

theorem lift_add (k : ℕ) (D D' : X → X → ℝ) : lift e c p k (fun x y => D x y + D' x y) =
    lift e c p k D + lift e c p k D' := by
  ext a b
  simp only [lift,of_apply,Matrix.add_apply]
  split_ifs <;> ring

theorem lift_smul (k : ℕ) (t : ℝ) (D : X → X → ℝ) : lift e c p k (fun x y => t * D x y) =
    t • lift e c p k D := by
  ext a b
  simp only [lift,of_apply,Matrix.smul_apply,smul_eq_mul]
  split_ifs <;> ring

theorem lift_transpose (k : ℕ) {D : X → X → ℝ} (h : ∀ x y, D x y = D y x) :
    (lift e c p k D)ᵀ = lift e c p k D := by
  ext a b
  simp only [lift,of_apply,transpose_apply]
  rw [h (p b) (p a)]
  by_cases h₁ : k < e a <;> by_cases h₂ : k < e b <;> simp [h₁,h₂,mul_comm (c a) (c b)]

/-- The tables of one label. The coefficient `H` belongs to the noise, `F` to the drift and `Λ`
to the losses. -/
theorem block_bound (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) : ∃ B > 0,
    ∀ (Ω : Type) [Fintype Ω] (T : Tree Ω), T.Regular κ → ∀ (K : ℕ) (ε : ℕ → Ω → ℝ), Row.Noise T K ε →
      ∀ (n X : Type) [Fintype n] [DecidableEq n] (e : n → ℕ) (c : n → ℝ) (p : n → X)
        (G H F Λ : ℕ → Ω → X → X → ℝ), (∀ a, e a ≤ K) → (∀ k ω, Kernel (G k ω)) →
        (∀ k ω, Kernel (Λ k ω)) → (∀ k < K, T.Known k (H k)) → (∀ k ω x y, H k ω x y = H k ω y x) →
        (∀ k < K, ∀ ω x y, G (k+1) ω x y - G k ω x y =
          ε k ω * H k ω x y + F k ω x y - Λ k ω x y) →
        ∀ C : Ω → Matrix n n ℝ, (∀ ω, (C ω).PosSemidef) →
          (∀ ω, ∀ s ≤ K, Below (∑ k ∈ range s, lift e c p k (F k ω)) (C ω)) →
          ∃ D : Ω → Matrix n n ℝ, (∀ ω, (D ω).PosSemidef) ∧
            (∀ ω, ∀ s ≤ K, Below (cut e s (frozen e c p (fun k => G k ω) s)) (D ω)) ∧
            T.moment (4*r) (fun ω => norm 4 (D ω)) ≤ B * (
              T.moment (4*r) (fun ω => norm 4 (frozen e c p (fun k => G k ω) 0)) +
              T.moment (4*r) (fun ω => norm 4 (stack K fun k => lift e c p k (H k ω))) +
              T.moment (4*r) (fun ω => norm 4 (C ω))) ∧
            T.moment (4*r) (fun ω => norm 4 (∑ k ∈ range K, lift e c p k (Λ k ω))) ≤ B * (
              T.moment (4*r) (fun ω => norm 4 (frozen e c p (fun k => G k ω) 0)) +
              T.moment (4*r) (fun ω => norm 4 (stack K fun k => lift e c p k (H k ω))) +
              T.moment (4*r) (fun ω => norm 4 (C ω))) := by
  obtain ⟨B₁,hB₁,h₁⟩ := path_bound r hr hκ
  obtain ⟨B₂,hB₂,h₂⟩ := table_bound
  refine ⟨B₂ * (1 + B₁),by positivity,fun Ω _ T hT K ε hε n X _ _ e c p G H F Λ he hG hΛ hH hHs hs C hC hF => ?_⟩
  have hr' : (1:ℝ) ≤ 4*r := by
    have : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  obtain ⟨M,hM,h₃,h₄⟩ := h₁ Ω T hT K ε hε n (fun k ω => lift e c p k (H k ω))
    (fun k hk => (hH k hk).comp fun D => lift e c p k D) fun k ω => lift_transpose k (hHs k ω)
  have h₅ (ω : Ω) := h₂ e c p (fun k => G k ω)
    (fun k x y => ε k ω * H k ω x y + F k ω x y) (fun k => Λ k ω) K he (fun k => hG k ω)
    (fun k => hΛ k ω) (fun k hk x y => hs k hk ω x y) (M ω + C ω) ((hM ω).add (hC ω)) (fun s hs' => by
      have h₆ : ∑ k ∈ range s, lift e c p k (fun x y => ε k ω * H k ω x y + F k ω x y) =
          ∑ k ∈ range s, ε k ω • lift e c p k (H k ω) + ∑ k ∈ range s, lift e c p k (F k ω) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun k _ => by
          rw [lift_add k (fun x y => ε k ω * H k ω x y) (F k ω),lift_smul]
      rw [h₆,Below,add_sub_add_comm]
      exact PosSemidef.add (h₄ s hs' ω).1 (hF ω s hs'))
  choose h₆ D hD h₇ h₈ using h₅
  let A₀ : Ω → ℝ := fun ω => norm 4 (frozen e c p (fun k => G k ω) 0)
  let N : Ω → ℝ := fun ω => norm 4 (stack K fun k => lift e c p k (H k ω))
  have key (Y : Ω → ℝ) (hY : ∀ ω, 0 ≤ Y ω) (hY' : ∀ ω, Y ω ≤ B₂ * (A₀ ω + norm 4 (M ω + C ω))) :
      T.moment (4*r) Y ≤ B₂ * (1 + B₁) * (T.moment (4*r) A₀ + T.moment (4*r) N +
        T.moment (4*r) fun ω => norm 4 (C ω)) := by
    have k₁ : T.moment (4*r) Y ≤ T.moment (4*r) fun ω =>
        B₂ * ((A₀ ω + norm 4 (M ω)) + norm 4 (C ω)) := by
      refine T.moment_mono (by linarith) fun ω => ?_
      rw [abs_of_nonneg (hY ω)]
      refine ((hY' ω).trans (mul_le_mul_of_nonneg_left ?_ hB₂.le)).trans (le_abs_self _)
      have := norm_add_le (p := 4) (by norm_num) (M ω) (C ω)
      linarith
    rw [T.moment_smul (by linarith),abs_of_pos hB₂] at k₁
    have k₂ := T.moment_add_le hr' (fun ω => A₀ ω + norm 4 (M ω)) fun ω => norm 4 (C ω)
    have k₃ := T.moment_add_le hr' A₀ fun ω => norm 4 (M ω)
    have k₄ := T.moment_nonneg (4*r) A₀
    have k₅ := T.moment_nonneg (4*r) N
    have k₆ := T.moment_nonneg (4*r) fun ω => norm 4 (C ω)
    rw [mul_assoc]
    refine k₁.trans (mul_le_mul_of_nonneg_left ?_ hB₂.le)
    have k₇ := mul_nonneg hB₁ k₄
    have k₈ := mul_nonneg hB₁ k₆
    change T.moment (4*r) (fun ω => norm 4 (M ω)) ≤ B₁ * T.moment (4*r) N at h₃
    linarith
  exact ⟨D,hD,h₈,key _ (fun ω => norm_nonneg _ _) h₇,key _ (fun ω => norm_nonneg _ _) h₆⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
