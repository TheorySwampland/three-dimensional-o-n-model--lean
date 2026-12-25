module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Noise
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Rough
public import Mathlib.Analysis.Convex.Mul

/-! The rough bound of the values of a rectangular martingale, slow/far.md, the section on the
rough bound of all the frozen rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Finset Matrix

variable {Ω : Type} [Fintype Ω] {T : Tree Ω} {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

theorem sq_cond_le (s : ℕ) (X : Ω → ℝ) (ω : Ω) :
    T.cond s X ω ^ 2 ≤ T.cond s (fun ω => X ω ^ 2) ω :=
  Tree.map_cond_le (C := Set.univ) (φ := fun x : ℝ => x^2) (Even.convexOn_pow (n := 2) even_two)
    (fun _ => Set.mem_univ _) ω

omit [DecidableEq m] [DecidableEq n] in
/-- The square of a conditional mean lies below the conditional mean of the square. -/
theorem cond_mul_transpose_le (s : ℕ) (A : Ω → Matrix m n ℝ) (ω : Ω) :
    Below (T.cond s A ω * (T.cond s A ω)ᵀ) (T.cond s (fun ω => A ω * (A ω)ᵀ) ω) := by
  have hE := Tree.cond_posSemidef (T := T) (s := s) (fun ω => posSemidef_mul_transpose (A ω)) ω
  refine (below_mul_transpose hE).mpr fun x => ?_
  let f : Matrix m m ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => x ⬝ᵥ M *ᵥ x
      map_add' := fun M N => by rw [add_mulVec,dotProduct_add]
      map_smul' := fun t M => by rw [smul_mulVec,dotProduct_smul]; rfl }
  let g (i : n) : Matrix m n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => (Mᵀ *ᵥ x) i
      map_add' := fun M N => by rw [transpose_add,add_mulVec]; rfl
      map_smul' := fun t M => by rw [transpose_smul,smul_mulVec]; rfl }
  have h₁ : x ⬝ᵥ T.cond s (fun ω => A ω * (A ω)ᵀ) ω *ᵥ x =
      ∑ i, T.cond s (fun ω => g i (A ω) ^ 2) ω := by
    have h₂ := T.map_cond f s (fun ω => A ω * (A ω)ᵀ) ω
    have h₃ : (fun ω => f (A ω * (A ω)ᵀ)) = fun ω => ∑ i, g i (A ω) ^ 2 := by
      funext ω
      change x ⬝ᵥ (A ω * (A ω)ᵀ) *ᵥ x = _
      rw [dot_mul_transpose]
      exact sum_congr rfl fun i _ => (sq _).symm
    rw [h₃,T.cond_sum] at h₂
    exact h₂
  rw [h₁]
  refine sum_le_sum fun i _ => ?_
  have h₂ := T.map_cond (g i) s A ω
  change g i (T.cond s A ω) * g i (T.cond s A ω) ≤ _
  rw [h₂,← sq]
  exact sq_cond_le s _ ω

/-- The rough bound of a rectangular martingale. -/
theorem rough_path (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) : ∃ B, 0 ≤ B ∧
    ∀ (Ω : Type) [Fintype Ω] (T : Tree Ω), T.Regular κ → ∀ (K : ℕ) (ε : ℕ → Ω → ℝ), Row.Noise T K ε →
      ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
        (N : ℕ → Ω → Matrix m n ℝ), (∀ k < K, T.Known k (N k)) → ∃ a : Ω → ℝ, (∀ ω, 0 ≤ a ω) ∧
          (∀ ω, Rough K (fun s => ∑ k ∈ range s, ε k ω • N k ω) (a ω)) ∧
          T.moment (4*r) a ≤ B * T.moment (4*r) fun ω =>
            √(norm 2 (∑ k ∈ range K, (N k ω)ᵀ * N k ω) + norm 2 (∑ k ∈ range K, N k ω * (N k ω)ᵀ)) := by
  obtain ⟨A,hA,h⟩ := path_moment r hr hκ
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨D,hD,h'⟩ := common_cond (p := 2*r) (q := 2) (by linarith) le_rfl
  refine ⟨√D * A,by positivity,fun Ω _ T hT K ε hε m n _ _ _ _ N hN => ?_⟩
  let M : Ω → Matrix m n ℝ := path K ε N K
  obtain ⟨C,hC,h₁,h₂⟩ := h' T (fun ω => posSemidef_mul_transpose (M ω)) (K+1)
  have hn (ω : Ω) : norm 2 (M ω * (M ω)ᵀ) = |norm 4 (M ω)| ^ (2:ℝ) := by
    have h₃ := norm_transpose_mul_self (p := 2) (by norm_num) (M ω)ᵀ
    rw [transpose_transpose,norm_transpose (by norm_num)] at h₃
    rw [h₃,abs_of_nonneg (norm_nonneg _ _),Real.rpow_two]
    norm_num
  refine ⟨fun ω => √(norm 2 (C ω)),fun ω => Real.sqrt_nonneg _,fun ω => ⟨C ω,hC ω,?_,fun s hs => ?_⟩,?_⟩
  · rw [Real.sq_sqrt (norm_nonneg _ _)]
  · have h₃ := (path_martingale hε hN).cond_eq (known_path hε hN s) hs
    have h₄ := cond_mul_transpose_le (T := T) s M ω
    rw [h₃,path_eq N hs] at h₄
    exact h₄.trans (h₂ s (Nat.lt_succ_of_le hs) ω)
  · have h₃ : T.moment (4*r) (fun ω => √(norm 2 (C ω))) = √(T.moment (2*r) fun ω => norm 2 (C ω)) := by
      have h₄ := T.moment_pow (p := 4*r) (q := 1/2) (by linarith) (by norm_num) fun ω => norm 2 (C ω)
      rw [show (1/2 : ℝ) * (4*r) = 2*r by ring] at h₄
      rw [Real.sqrt_eq_rpow,← h₄]
      congr 1
      funext ω
      rw [Real.sqrt_eq_rpow,abs_of_nonneg (norm_nonneg _ _)]
    have h₅ : T.moment (2*r) (fun ω => norm 2 (M ω * (M ω)ᵀ)) =
        T.moment (4*r) (fun ω => norm 4 (M ω)) ^ 2 := by
      have h₆ := T.moment_pow (p := 2*r) (q := 2) (by linarith) (by norm_num) fun ω => norm 4 (M ω)
      simp only [← hn] at h₆
      rw [h₆,Real.rpow_two]
      congr 2
      ring
    rw [h₃]
    simp only [Tree.mixed] at h₁
    rw [h₅] at h₁
    refine (Real.sqrt_le_sqrt h₁).trans ?_
    rw [Real.sqrt_mul hD,Real.sqrt_sq (T.moment_nonneg _ _),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have h₇ := h Ω T hT K ε hε m n N hN
    simp only [M,path_eq N le_rfl]
    exact h₇

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
