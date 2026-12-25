module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Halt
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Martingale
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Cross

/-! The rectangle of the frozen tables with two labels up to the common stop, in moments,
positive/controller.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Finset Matrix

variable {n X : Type} {e : n → ℕ} {c c' : n → ℝ} {p : n → X}

theorem raise_add (k : ℕ) (D D' : X → X → ℝ) : raise e c c' p k (fun x y => D x y + D' x y) =
    raise e c c' p k D + raise e c c' p k D' := by
  ext a b
  simp only [raise,of_apply,Matrix.add_apply]
  split_ifs <;> ring

theorem raise_smul (k : ℕ) (t : ℝ) (D : X → X → ℝ) : raise e c c' p k (fun x y => t * D x y) =
    t • raise e c c' p k D := by
  ext a b
  simp only [raise,of_apply,Matrix.smul_apply,smul_eq_mul]
  split_ifs <;> ring

theorem raise_transpose (k : ℕ) {D : X → X → ℝ} (h : ∀ x y, D x y = D y x) :
    (raise e c c' p k D)ᵀ = raise e c' c p k D := by
  ext a b
  simp only [raise,of_apply,transpose_apply]
  rw [h (p b) (p a)]
  by_cases h₁ : k < e a <;> by_cases h₂ : k < e b <;> simp [h₁,h₂,mul_comm (c b) (c' a)]

variable [Fintype n] [DecidableEq n]

theorem Rough.norm_le {l : Type} [Fintype l] [DecidableEq l] {S : ℕ} {M : ℕ → Matrix l n ℝ} {a : ℝ}
    (h : Rough S M a) (ha : 0 ≤ a) {s : ℕ} (hs : s ≤ S) : norm 4 (M s) ≤ a := by
  obtain ⟨E,hE,h₁,h₂⟩ := h
  have h₃ := (norm_mono (p := 2) (by norm_num) (posSemidef_mul_transpose (M s)) (h₂ s hs)).trans h₁
  have h₄ := norm_transpose_mul_self (p := 2) (by norm_num) (M s)ᵀ
  rw [transpose_transpose,norm_transpose (by norm_num)] at h₄
  norm_num at h₄
  rw [h₄] at h₃
  exact (pow_le_pow_iff_left₀ (norm_nonneg _ _) ha two_ne_zero).mp h₃

/-- The rough bound of a rectangle up to the common stop. -/
theorem rectangle_bound (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) : ∃ B > 0,
    ∀ (Ω : Type) [Fintype Ω] (T : Tree Ω), T.Regular κ → ∀ (K : ℕ) (ε : ℕ → Ω → ℝ), Row.Noise T K ε →
      ∀ (act : ℕ → Ω → Prop), (∀ j ≤ K, T.Known j (act j)) →
      ∀ (n X : Type) [Fintype n] [DecidableEq n] (e : n → ℕ) (c c' : n → ℝ) (p : n → X)
        (G H F Λ : ℕ → Ω → X → X → ℝ), (∀ k ω, Kernel (G k ω)) → (∀ k ω, Kernel (Λ k ω)) →
        (∀ k < K, T.Known k (H k)) → (∀ k ω x y, H k ω x y = H k ω y x) →
        (∀ k < K, ∀ ω x y, G (k+1) ω x y - G k ω x y =
          ε k ω * H k ω x y + F k ω x y - Λ k ω x y) →
        ∀ f : Ω → ℝ, (∀ ω, 0 ≤ f ω) → (∀ ω, Rough K (fun s => ∑ k ∈ range s,
          raise e c c' p k (held (live act) F k ω)) (f ω)) →
          ∃ a : Ω → ℝ, (∀ ω, 0 ≤ a ω) ∧
            (∀ ω, Rough K (cross e c c' p fun k => halted act G k ω) (a ω)) ∧
            T.moment (4*r) a ≤ B * (
              T.moment (4*r) (fun ω => √(norm 4 (frozen e c p (fun k => G k ω) 0)) *
                √(norm 4 (frozen e c' p (fun k => G k ω) 0))) +
              T.moment (4*r) (fun ω => norm 4 (stack K fun k => raise e c c' p k (held (live act) H k ω))) +
              T.moment (4*r) (fun ω => norm 4 (stack K fun k => raise e c' c p k (held (live act) H k ω))) +
              T.moment (4*r) f +
              T.moment (4*r) (fun ω => √(norm 4 (∑ k ∈ range K, lift e c p k (held (live act) Λ k ω))) *
                √(norm 4 (∑ k ∈ range K, lift e c' p k (held (live act) Λ k ω))))) := by
  obtain ⟨B,hB,h⟩ := rough_path r hr hκ
  obtain ⟨C,hC,h'⟩ := rough_cross
  refine ⟨1 + B + C,by positivity,fun Ω _ T hT K ε hε act ha n X _ _ e c c' p G H F Λ hG hΛ hH hHs hs
    f hf0 hf => ?_⟩
  have hr' : (1:ℝ) ≤ 4*r := by
    have : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hHs' (k : ℕ) (ω : Ω) (x y : X) : held (live act) H k ω x y = held (live act) H k ω y x := by
    by_cases h₂ : live act k ω
    · rw [held_on h₂,hHs]
    · rw [held_off h₂]
      rfl
  obtain ⟨b,hb0,hb,hbm⟩ := h Ω T hT K ε hε n n (fun k ω => raise e c c' p k (held (live act) H k ω))
    fun k hk => (held_known (live_known fun j hj => ha j (by omega)) (hH k hk)).comp
      fun D => raise e c c' p k D
  let h₁ : Ω → ℝ := fun ω => norm 4 (stack K fun k => raise e c c' p k (held (live act) H k ω))
  let h₂ : Ω → ℝ := fun ω => norm 4 (stack K fun k => raise e c' c p k (held (live act) H k ω))
  let z : Ω → ℝ := fun ω => √(norm 4 (frozen e c p (fun k => G k ω) 0)) *
    √(norm 4 (frozen e c' p (fun k => G k ω) 0))
  let d : Ω → ℝ := fun ω => √(norm 4 (∑ k ∈ range K, lift e c p k (held (live act) Λ k ω))) *
    √(norm 4 (∑ k ∈ range K, lift e c' p k (held (live act) Λ k ω)))
  have hz0 (ω : Ω) : 0 ≤ z ω := by positivity
  have hd0 (ω : Ω) : 0 ≤ d ω := by positivity
  have hbm' : T.moment (4*r) b ≤ B * (T.moment (4*r) h₁ + T.moment (4*r) h₂) := by
    refine hbm.trans (mul_le_mul_of_nonneg_left ((T.moment_mono (by linarith) fun ω => ?_).trans
      (T.moment_add_le hr' h₁ h₂)) hB)
    have e₁ : norm 2 (∑ k ∈ range K, (raise e c c' p k (held (live act) H k ω))ᵀ *
        raise e c c' p k (held (live act) H k ω)) = h₁ ω ^ 2 := by
      rw [← stack_mul,norm_transpose_mul_self (by norm_num)]
      norm_num [h₁]
    have e₂ : norm 2 (∑ k ∈ range K, raise e c c' p k (held (live act) H k ω) *
        (raise e c c' p k (held (live act) H k ω))ᵀ) = h₂ ω ^ 2 := by
      have e₃ (k : ℕ) : raise e c c' p k (held (live act) H k ω) =
          (raise e c' c p k (held (live act) H k ω))ᵀ := (raise_transpose k (hHs' k ω)).symm
      have e₄ : ∑ k ∈ range K, raise e c c' p k (held (live act) H k ω) *
          (raise e c c' p k (held (live act) H k ω))ᵀ = ∑ k ∈ range K,
            (raise e c' c p k (held (live act) H k ω))ᵀ * raise e c' c p k (held (live act) H k ω) :=
        sum_congr rfl fun k _ => by rw [e₃ k,transpose_transpose]
      rw [e₄,← stack_mul,norm_transpose_mul_self (by norm_num)]
      norm_num [h₂]
    have p₁ : 0 ≤ h₁ ω := norm_nonneg _ _
    have p₂ : 0 ≤ h₂ ω := norm_nonneg _ _
    rw [e₁,e₂,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (add_nonneg p₁ p₂)]
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg p₁ p₂,by nlinarith⟩
  refine ⟨fun ω => z ω + (b ω + f ω) + C * d ω,fun ω => ?_,fun ω => ?_,?_⟩
  · have := hz0 ω
    have := hb0 ω
    have := hf0 ω
    have := mul_nonneg hC.le (hd0 ω)
    positivity
  · have k₁ : Rough K (fun s => ∑ k ∈ range s, raise e c c' p k
        (fun x y => ε k ω * held (live act) H k ω x y + held (live act) F k ω x y)) (b ω + f ω) := by
      refine ((hb ω).add (hf ω) (hb0 ω) (hf0 ω)).congr fun s _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k _ => by
        rw [raise_add k (fun x y => ε k ω * held (live act) H k ω x y) (held (live act) F k ω),raise_smul]
    have k₂ := h' e c c' p (fun k => halted act G k ω)
      (fun k x y => ε k ω * held (live act) H k ω x y + held (live act) F k ω x y)
      (fun k => held (live act) Λ k ω) K (fun k => hG _ ω) (fun k => held_kernel (fun k ω _ => hΛ k ω) k ω)
      (fun k hk x y => halted_step hs k hk ω x y) (b ω + f ω) (add_nonneg (hb0 ω) (hf0 ω)) k₁
    have k₃ (c : n → ℝ) : frozen e c p (fun k => halted act G k ω) 0 = frozen e c p (fun k => G k ω) 0 := by
      ext a b
      simp only [frozen,of_apply,halted,Nat.zero_min,clock_zero]
    rw [k₃,k₃] at k₂
    exact k₂
  · have m₁ := T.moment_add_le hr' (fun ω => z ω + (b ω + f ω)) fun ω => C * d ω
    have m₂ := T.moment_add_le hr' z fun ω => b ω + f ω
    have m₃ := T.moment_add_le hr' b f
    rw [T.moment_smul (by linarith),abs_of_pos hC] at m₁
    have q₁ := T.moment_nonneg (4*r) z
    have q₂ := T.moment_nonneg (4*r) h₁
    have q₃ := T.moment_nonneg (4*r) h₂
    have q₄ := T.moment_nonneg (4*r) f
    have q₅ := T.moment_nonneg (4*r) d
    change _ ≤ (1 + B + C) * (T.moment (4*r) z + T.moment (4*r) h₁ + T.moment (4*r) h₂ +
      T.moment (4*r) f + T.moment (4*r) d)
    have q₆ := mul_nonneg hB (add_nonneg (add_nonneg q₁ q₄) q₅)
    have q₇ := mul_nonneg hC.le (add_nonneg (add_nonneg (add_nonneg q₁ q₂) q₃) q₄)
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
