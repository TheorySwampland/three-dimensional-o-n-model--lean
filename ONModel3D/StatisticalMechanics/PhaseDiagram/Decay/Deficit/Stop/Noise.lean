module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Noise
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Square
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Dominate.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Deduction

/-! The matrix martingale with given coefficients: its moments, and one matrix above all its
values, positive/dominance.md (3), positive/controller.md, the section on domination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Finset Matrix

variable {Ω : Type} [Fintype Ω] {T : Tree Ω} {K : ℕ} {ε : ℕ → Ω → ℝ}

theorem cond_noise (hε : Row.Noise T K ε) {k : ℕ} (hk : k < K) : T.cond k (ε k) = 0 := by
  have h₁ := T.mean_cond_mul k (ε k) (T.cond k (ε k))
  have h₀ : T.cond k (T.cond k (ε k)) = T.cond k (ε k) := Tree.cond_of_known (T.known_cond k (ε k))
  rw [h₀] at h₁
  have h₂ := hε.center k hk _ (T.known_cond k (ε k))
  have h₃ : T.mean (fun ω => T.cond k (ε k) ω * T.cond k (ε k) ω) = 0 := by
    rw [h₁,← h₂]
    exact congrArg T.mean (funext fun ω => mul_comm _ _)
  funext ω
  have h₄ := (sum_eq_zero_iff_of_nonneg fun ω _ =>
    mul_nonneg (T.pos ω).le (mul_self_nonneg (T.cond k (ε k) ω))).mp h₃ ω (mem_univ ω)
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp h₄).resolve_left (T.pos ω).ne')

section Vector

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem cond_smul_known {s : ℕ} {a : Ω → ℝ} {X : Ω → E} (h : T.Known s X) (ω : Ω) :
    T.cond s (fun ω => a ω • X ω) ω = T.cond s a ω • X ω := by
  have h₁ := T.cond_known_map h (fun x => LinearMap.toSpanSingleton ℝ E x) a ω
  simpa only [LinearMap.toSpanSingleton_apply] using h₁

/-- The martingale with vector coefficients up to the last step. -/
def path (K : ℕ) (ε : ℕ → Ω → ℝ) (N : ℕ → Ω → E) (s : ℕ) (ω : Ω) : E :=
  ∑ k ∈ range s, ε k ω • if k < K then N k ω else 0

omit [Fintype Ω] in
theorem path_eq (N : ℕ → Ω → E) {s : ℕ} (hs : s ≤ K) (ω : Ω) :
    path K ε N s ω = ∑ k ∈ range s, ε k ω • N k ω :=
  sum_congr rfl fun k hk => by rw [ite_eq_left ((mem_range.mp hk).trans_le hs)]

omit [Fintype Ω] in
theorem path_succ (N : ℕ → Ω → E) (s : ℕ) (ω : Ω) : path K ε N (s+1) ω =
    path K ε N s ω + ε s ω • if s < K then N s ω else 0 := sum_range_succ _ _

theorem known_path (hε : Row.Noise T K ε) {N : ℕ → Ω → E} (hN : ∀ k < K, T.Known k (N k)) (s : ℕ) :
    T.Known s (path K ε N s) := fun ω ω' h => by
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  split_ifs with h₁
  · rw [hε.known k h₁ ω ω' (T.anti hk' h),hN k h₁ ω ω' (T.anti hk'.le h)]
  · rw [smul_zero,smul_zero]

theorem path_martingale (hε : Row.Noise T K ε) {N : ℕ → Ω → E} (hN : ∀ k < K, T.Known k (N k)) :
    T.Martingale (path K ε N) := fun s => by
  have h₁ : path K ε N (s+1) = fun ω => path K ε N s ω + ε s ω • if s < K then N s ω else 0 :=
    funext fun ω => path_succ N s ω
  rw [h₁,T.cond_add,Tree.cond_of_known (known_path hε hN s)]
  funext ω
  split_ifs with h
  · rw [cond_smul_known (hN s h),cond_noise hε h]
    simp
  · simp only [smul_zero]
    rw [T.cond_const,add_zero]

end Vector

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in
theorem cond_square_le (hε : Row.Noise T K ε) {N : ℕ → Ω → Matrix m n ℝ}
    (hN : ∀ k < K, T.Known k (N k)) (ω : Ω) :
    norm 2 (∑ s ∈ range K, T.cond s (fun ω => (path K ε N (s+1) ω - path K ε N s ω)ᵀ *
      (path K ε N (s+1) ω - path K ε N s ω)) ω) ≤ 9/4 * norm 2 (∑ s ∈ range K, (N s ω)ᵀ * N s ω) := by
  have h₁ (s : ℕ) (hs : s ∈ range K) : T.cond s (fun ω => (path K ε N (s+1) ω - path K ε N s ω)ᵀ *
      (path K ε N (s+1) ω - path K ε N s ω)) ω =
        T.cond s (fun ω => ε s ω ^ 2) ω • ((N s ω)ᵀ * N s ω) := by
    have hs' := mem_range.mp hs
    have h₂ : (fun ω => (path K ε N (s+1) ω - path K ε N s ω)ᵀ *
        (path K ε N (s+1) ω - path K ε N s ω)) = fun ω => ε s ω ^ 2 • ((N s ω)ᵀ * N s ω) := by
      funext ω
      rw [path_succ,add_sub_cancel_left,ite_eq_left hs',transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
        smul_smul,sq]
    rw [h₂]
    exact cond_smul_known ((hN s hs').comp fun A => Aᵀ * A) ω
  rw [sum_congr rfl h₁]
  have h₃ (s : ℕ) : ((N s ω)ᵀ * N s ω).PosSemidef := posSemidef_transpose_mul _
  have h₄ (s : ℕ) : 0 ≤ T.cond s (fun ω => ε s ω ^ 2) ω := Tree.cond_nonneg (fun _ => sq_nonneg _) ω
  have h₅ (s : ℕ) (hs : s ∈ range K) : T.cond s (fun ω => ε s ω ^ 2) ω ≤ 9/4 := by
    have h₆ := Tree.cond_mono (T := T) (s := s) (hε.upper s (mem_range.mp hs)) ω
    rwa [T.cond_const] at h₆
  have h₆ : Below (∑ s ∈ range K, T.cond s (fun ω => ε s ω ^ 2) ω • ((N s ω)ᵀ * N s ω))
      ((9/4 : ℝ) • ∑ s ∈ range K, (N s ω)ᵀ * N s ω) := by
    rw [Below,smul_sum,← sum_sub_distrib]
    refine posSemidef_sum _ fun s hs => ?_
    rw [← sub_smul]
    exact (h₃ s).smul (sub_nonneg.mpr (h₅ s hs))
  refine (norm_mono (by norm_num) (posSemidef_sum _ fun s _ => (h₃ s).smul (h₄ s)) h₆).trans_eq ?_
  rw [norm_smul (by norm_num),abs_of_pos (by norm_num)]

/-- The moments of the martingale, from the two squares of the coefficients. -/
theorem path_moment (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) : ∃ C, 0 ≤ C ∧
    ∀ (Ω : Type) [Fintype Ω] (T : Tree Ω), T.Regular κ → ∀ (K : ℕ) (ε : ℕ → Ω → ℝ), Row.Noise T K ε →
      ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
        (N : ℕ → Ω → Matrix m n ℝ), (∀ k < K, T.Known k (N k)) →
        T.moment (4*r) (fun ω => norm 4 (∑ k ∈ range K, ε k ω • N k ω)) ≤
          C * T.moment (4*r) fun ω => √(norm 2 (∑ k ∈ range K, (N k ω)ᵀ * N k ω) +
            norm 2 (∑ k ∈ range K, N k ω * (N k ω)ᵀ)) := by
  obtain ⟨C,hC,h⟩ := matrix_square r hr hκ
  refine ⟨C * (3/2),by positivity,fun Ω _ T hT K ε hε m n _ _ _ _ N hN => ?_⟩
  have h₁ := h Ω T hT m n (path K ε N) (path_martingale hε hN) (by funext ω; simp [path]) K
  simp only [path_eq N le_rfl] at h₁
  refine h₁.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hr' : (0:ℝ) < 4*r := by positivity
  rw [← abs_of_pos (show (0:ℝ) < 3/2 by norm_num),← T.moment_smul hr']
  refine T.moment_mono hr'.le fun ω => ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
  have h₂ := cond_square_le hε hN ω
  have h₃ := cond_square_le hε (N := fun k ω => (N k ω)ᵀ)
    (fun k hk => (hN k hk).comp fun A => Aᵀ) ω
  have h₄ (s : ℕ) (ω : Ω) : path K ε (fun k ω => (N k ω)ᵀ) s ω = (path K ε N s ω)ᵀ := by
    simp only [path,transpose_sum,transpose_smul]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  simp only [h₄,← transpose_sub,transpose_transpose] at h₃
  refine (Real.sqrt_le_sqrt (add_le_add h₂ h₃)).trans_eq ?_
  rw [← mul_add,Real.sqrt_mul (by norm_num)]
  congr 1
  rw [show (9/4 : ℝ) = (3/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]

/-- One matrix above all the values of a symmetric martingale. -/
theorem path_bound (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) : ∃ B, 0 ≤ B ∧
    ∀ (Ω : Type) [Fintype Ω] (T : Tree Ω), T.Regular κ → ∀ (K : ℕ) (ε : ℕ → Ω → ℝ), Row.Noise T K ε →
      ∀ (n : Type) [Fintype n] [DecidableEq n] (N : ℕ → Ω → Matrix n n ℝ),
        (∀ k < K, T.Known k (N k)) → (∀ k ω, (N k ω)ᵀ = N k ω) →
        ∃ C : Ω → Matrix n n ℝ, (∀ ω, (C ω).PosSemidef) ∧
          T.moment (4*r) (fun ω => norm 4 (C ω)) ≤
            B * T.moment (4*r) (fun ω => norm 4 (stack K fun k => N k ω)) ∧
          ∀ s ≤ K, ∀ ω, Below (∑ k ∈ range s, ε k ω • N k ω) (C ω) ∧
            Below (-∑ k ∈ range s, ε k ω • N k ω) (C ω) := by
  obtain ⟨A,hA,h⟩ := path_moment r hr hκ
  have hr' : (1:ℝ) < 4*r := by
    have : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  obtain ⟨D,hD,h'⟩ := common_bound (p := 4*r) (q := 4) hr' (by norm_num)
  refine ⟨D * (A * √2),by positivity,fun Ω _ T hT K ε hε n _ _ N hN hs => ?_⟩
  have hH (ω : Ω) : (path K ε N K ω).IsHermitian := by
    rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,path_eq N le_rfl,transpose_sum]
    exact sum_congr rfl fun k _ => by rw [transpose_smul,hs]
  obtain ⟨C,hC,h₁,h₂⟩ := h' T hH (K+1)
  refine ⟨C,hC,?_,fun s hs' ω => ?_⟩
  · have h₃ := h Ω T hT K ε hε n n N hN
    have h₄ (ω : Ω) : √(norm 2 (∑ k ∈ range K, (N k ω)ᵀ * N k ω) +
        norm 2 (∑ k ∈ range K, N k ω * (N k ω)ᵀ)) = √2 * norm 4 (stack K fun k => N k ω) := by
      have h₅ : ∑ k ∈ range K, N k ω * (N k ω)ᵀ = ∑ k ∈ range K, (N k ω)ᵀ * N k ω :=
        sum_congr rfl fun k _ => by rw [hs]
      rw [h₅,← two_mul,Real.sqrt_mul (by norm_num),← stack_mul,norm_transpose_mul_self (by norm_num),
        Real.sqrt_sq (norm_nonneg _ _)]
      norm_num
    simp only [h₄] at h₃
    rw [T.moment_smul (by linarith),abs_of_nonneg (Real.sqrt_nonneg 2)] at h₃
    simp only [Tree.mixed,path_eq N le_rfl] at h₁
    refine h₁.trans ?_
    rw [mul_assoc D,mul_assoc A]
    exact mul_le_mul_of_nonneg_left h₃ hD
  · have h₃ := h₂ s (Nat.lt_succ_of_le hs') ω
    have h₄ := (path_martingale hε hN).cond_eq (known_path hε hN s) hs'
    rw [h₄,path_eq N hs'] at h₃
    exact h₃

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
