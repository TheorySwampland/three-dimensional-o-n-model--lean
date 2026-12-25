module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Deduct
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Rough
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Corner

/-! Rectangles of the frozen pair tables with different labels on the two sides, and the rough
bound of all their rows, positive/controller.md (7). A label is part of the weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Finset Matrix

variable {n X : Type} [Fintype n] [DecidableEq n] {e : n → ℕ} {c c' : n → ℝ} {p : n → X}
  {G P Λ : ℕ → X → X → ℝ}

/-- The pair table at the time `k` with two weights. -/
def cross (e : n → ℕ) (c c' : n → ℝ) (p : n → X) (G : ℕ → X → X → ℝ) (k : ℕ) : Matrix n n ℝ :=
  Matrix.of fun a b => c a * c' b * G (min k (min (e a) (e b))) (p a) (p b)

/-- A change of the pair table at the step `k` with two weights. -/
def raise (e : n → ℕ) (c c' : n → ℝ) (p : n → X) (k : ℕ) (D : X → X → ℝ) : Matrix n n ℝ :=
  Matrix.of fun a b => if k < e a ∧ k < e b then c a * c' b * D (p a) (p b) else 0

omit [Fintype n] [DecidableEq n] in
theorem cross_self : cross e c c p G = frozen e c p G := rfl

omit [Fintype n] [DecidableEq n] in
theorem raise_self (k : ℕ) (D : X → X → ℝ) : raise e c c p k D = lift e c p k D := rfl

omit [Fintype n] [DecidableEq n] in
theorem cross_succ (k : ℕ) : cross e c c' p G (k+1) =
    cross e c c' p G k + raise e c c' p k fun x y => G (k+1) x y - G k x y := by
  ext a b
  simp only [cross,raise,of_apply,Matrix.add_apply]
  by_cases h : k < e a ∧ k < e b
  · rw [ite_eq_left h,min_eq_left (by omega : k+1 ≤ min (e a) (e b)),
      min_eq_left (by omega : k ≤ min (e a) (e b))]
    ring
  · have h₁ : min (k+1) (min (e a) (e b)) = min k (min (e a) (e b)) := by omega
    rw [ite_eq_right h,h₁,add_zero]

omit [Fintype n] [DecidableEq n] in
theorem raise_sub (k : ℕ) (D D' : X → X → ℝ) : raise e c c' p k (fun x y => D x y - D' x y) =
    raise e c c' p k D - raise e c c' p k D' := by
  ext a b
  simp only [raise,of_apply,Matrix.sub_apply]
  split_ifs <;> ring

omit [Fintype n] [DecidableEq n] in
theorem cross_eq {K : ℕ} (hs : ∀ k < K, ∀ x y, G (k+1) x y - G k x y = P k x y - Λ k x y) {s : ℕ}
    (h : s ≤ K) : cross e c c' p G s = cross e c c' p G 0 + ∑ k ∈ range s, raise e c c' p k (P k) -
      ∑ k ∈ range s, raise e c c' p k (Λ k) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h₁ : (fun x y => G (s+1) x y - G s x y) = fun x y => P s x y - Λ s x y :=
      funext fun x => funext fun y => hs s (by omega) x y
    rw [cross_succ,ih (by omega),h₁,raise_sub,sum_range_succ,sum_range_succ]
    abel

/-- A positive change on the alive tables as a square, with any weights on the two sides. -/
theorem exists_raise {D : X → X → ℝ} (hD : Kernel D) (e : n → ℕ) (p : n → X) (k : ℕ) :
    ∃ W : Matrix n n ℝ, ∀ c c' : n → ℝ,
      raise e c c' p k D = (W * diagonal c)ᵀ * (W * diagonal c') := by
  obtain ⟨W,hW,hW'⟩ := exists_root (lift_pos (e := e) (c := fun _ => 1) (p := p) hD k)
  refine ⟨W,fun c c' => ?_⟩
  rw [transpose_mul,diagonal_transpose,posSemidef_transpose hW,Matrix.mul_assoc,← Matrix.mul_assoc W,
    hW']
  ext a b
  rw [diagonal_mul,mul_diagonal]
  simp only [raise,lift,of_apply]
  split_ifs <;> ring

/-- The accumulated losses with two weights as a product with a prefix of the times. -/
theorem exists_loss {Λ : ℕ → X → X → ℝ} (hΛ : ∀ k, Kernel (Λ k)) (e : n → ℕ) (p : n → X) (K : ℕ) :
    ∃ (t : Fin K × n → ℕ) (U : (n → ℝ) → Matrix (Fin K × n) n ℝ),
      (∀ c, norm 8 (U c) ^ 2 = norm 4 (∑ k ∈ range K, lift e c p k (Λ k))) ∧
      ∀ c c', ∀ s ≤ K, ∑ k ∈ range s, raise e c c' p k (Λ k) = (U c)ᵀ * past t s * U c' := by
  choose W hW using fun k => exists_raise (hΛ k) e p k
  refine ⟨fun q => q.1.val + 1,fun c => stack K fun k => W k * diagonal c,fun c => ?_,fun c c' s hs => ?_⟩
  · have h₁ := norm_transpose_mul_self (p := 4) (by norm_num) (stack K fun k => W k * diagonal c)
    norm_num at h₁
    rw [← h₁,stack_mul]
    exact congrArg (norm 4) (sum_congr rfl fun k _ => by rw [← hW k c c,raise_self])
  · ext a b
    rw [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [past,mul_diagonal,transpose_apply,stack,of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k => ∑ x, (W k x a * c a * if k + 1 ≤ s then 1 else 0) *
      (W k x b * c' b)) K]
    have h₁ (k : ℕ) : ∑ x, (W k x a * c a * if k + 1 ≤ s then 1 else 0) * (W k x b * c' b) =
        if k < s then raise e c c' p k (Λ k) a b else 0 := by
      split_ifs with h₂ h₃ h₃
      · rw [hW k c c',Matrix.mul_apply]
        exact sum_congr rfl fun x _ => by rw [transpose_apply,mul_diagonal,mul_diagonal,mul_one]
      · omega
      · omega
      · simp
    simp only [h₁]
    rw [← sum_filter]
    refine sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
    simp only [mem_filter,mem_range]
    omega

theorem cross_start_le (hG : ∀ k, Kernel (G k)) (c c' : n → ℝ) : norm 4 (cross e c c' p G 0) ≤
    √(norm 4 (frozen e c p G 0)) * √(norm 4 (frozen e c' p G 0)) := by
  have h₀ : (frozen e (fun _ => 1) p G 0).PosSemidef := by
    have h₁ := frozen_cut_pos (e := e) (c := fun _ => 1) (p := p) hG 0
    rwa [cut_eq_self fun _ _ _ => ⟨Nat.zero_le _,Nat.zero_le _⟩] at h₁
  obtain ⟨W,hW,hW'⟩ := exists_root h₀
  have h₁ (c c' : n → ℝ) : cross e c c' p G 0 = (W * diagonal c)ᵀ * (W * diagonal c') := by
    rw [transpose_mul,diagonal_transpose,posSemidef_transpose hW,Matrix.mul_assoc,← Matrix.mul_assoc W,
      hW']
    ext a b
    rw [diagonal_mul,mul_diagonal]
    simp only [cross,frozen,of_apply]
    ring
  have h₂ := norm_gram_mul_le (W * diagonal c) (W * diagonal c')
  rw [← h₁,← h₁,← h₁,cross_self,cross_self] at h₂
  rw [← Real.sqrt_mul (norm_nonneg _ _)]
  exact Real.le_sqrt_of_sq_le h₂

/-- The rough bound of all the rows of a rectangle. -/
theorem rough_cross : ∃ C > 0, ∀ {n X : Type} [Fintype n] [DecidableEq n] (e : n → ℕ) (c c' : n → ℝ)
    (p : n → X) (G P Λ : ℕ → X → X → ℝ) (K : ℕ), (∀ k, Kernel (G k)) → (∀ k, Kernel (Λ k)) →
    (∀ k < K, ∀ x y, G (k+1) x y - G k x y = P k x y - Λ k x y) → ∀ a : ℝ, 0 ≤ a →
    Rough K (fun s => ∑ k ∈ range s, raise e c c' p k (P k)) a →
    Rough K (cross e c c' p G) (√(norm 4 (frozen e c p G 0)) * √(norm 4 (frozen e c' p G 0)) + a +
      C * (√(norm 4 (∑ k ∈ range K, lift e c p k (Λ k))) *
        √(norm 4 (∑ k ∈ range K, lift e c' p k (Λ k))))) := by
  obtain ⟨C,hC,h⟩ := rough_prefix
  refine ⟨C,hC,fun {n X} _ _ e c c' p G P Λ K hG hΛ hs a ha hP => ?_⟩
  obtain ⟨t,U,h₁,h₂⟩ := exists_loss hΛ e p K
  have hU (c : n → ℝ) : norm 8 (U c) = √(norm 4 (∑ k ∈ range K, lift e c p k (Λ k))) := by
    rw [← h₁,Real.sqrt_sq (norm_nonneg _ _)]
  have h₃ := ((h K t (U c) (U c')).1.congr fun s hs' => (h₂ c c' s hs').symm).neg
  rw [hU,hU] at h₃
  have h₄ := (rough_const (S := K) (cross e c c' p G 0)).mono (norm_nonneg _ _)
    (cross_start_le hG c c')
  have h₅ := (h₄.add hP (by positivity) ha).add h₃ (by positivity) (by positivity)
  refine h₅.congr fun s hs' => ?_
  rw [cross_eq hs hs',sub_eq_add_neg]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
