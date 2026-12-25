module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Deduction

/-! Pair tables which are frozen at the endpoints of their rows and columns, and the bound of the
accumulated positive losses, positive/controller.md, the section on domination. The index `a`
carries a table `p a`, a weight `c a` and an endpoint `e a`; a label is a weight which vanishes
outside. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Finset Matrix

variable {n X : Type} [Fintype n] [DecidableEq n] {e : n → ℕ} {c : n → ℝ} {p : n → X}
  {G P Λ : ℕ → X → X → ℝ}

/-- The pair table at the time `k`, frozen at the endpoints. -/
def frozen (e : n → ℕ) (c : n → ℝ) (p : n → X) (G : ℕ → X → X → ℝ) (k : ℕ) : Matrix n n ℝ :=
  Matrix.of fun a b => c a * c b * G (min k (min (e a) (e b))) (p a) (p b)

/-- A change of the pair table at the step `k`, for the rows and columns which are still alive
after the step. -/
def lift (e : n → ℕ) (c : n → ℝ) (p : n → X) (k : ℕ) (D : X → X → ℝ) : Matrix n n ℝ :=
  Matrix.of fun a b => if k < e a ∧ k < e b then c a * c b * D (p a) (p b) else 0

/-- A positive kernel on finite tables. -/
def Kernel (D : X → X → ℝ) : Prop := (∀ x y, D x y = D y x) ∧
  ∀ (n : Type) [Fintype n] (p : n → X) (z : n → ℝ), 0 ≤ ∑ a, ∑ b, z a * z b * D (p a) (p b)

omit [Fintype n] [DecidableEq n] in
theorem frozen_succ (k : ℕ) : frozen e c p G (k+1) =
    frozen e c p G k + lift e c p k fun x y => G (k+1) x y - G k x y := by
  ext a b
  simp only [frozen,lift,of_apply,Matrix.add_apply]
  by_cases h : k < e a ∧ k < e b
  · rw [ite_eq_left h,min_eq_left (by omega : k+1 ≤ min (e a) (e b)),
      min_eq_left (by omega : k ≤ min (e a) (e b))]
    ring
  · have h₁ : min (k+1) (min (e a) (e b)) = min k (min (e a) (e b)) := by omega
    rw [ite_eq_right h,h₁,add_zero]

omit [Fintype n] [DecidableEq n] in
theorem lift_sub (k : ℕ) (D D' : X → X → ℝ) : lift e c p k (fun x y => D x y - D' x y) =
    lift e c p k D - lift e c p k D' := by
  ext a b
  simp only [lift,of_apply,Matrix.sub_apply]
  split_ifs <;> ring

omit [DecidableEq n] in
theorem lift_pos {D : X → X → ℝ} (hD : Kernel D) (k : ℕ) : (lift e c p k D).PosSemidef := by
  refine posSemidef_iff.mpr ⟨?_,fun z => ?_⟩
  · ext a b
    simp only [lift,of_apply,conjTranspose_apply,star_trivial]
    rw [hD.1 (p b) (p a)]
    by_cases h₁ : k < e a <;> by_cases h₂ : k < e b <;>
      simp [h₁,h₂,mul_comm (c a) (c b)]
  · have h := hD.2 n p fun a => if k < e a then c a * z a else 0
    refine h.trans (le_of_eq ?_)
    simp only [dotProduct,mulVec,lift,of_apply,mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases h₁ : k < e a <;> by_cases h₂ : k < e b <;> simp [h₁,h₂]
    ring

omit [DecidableEq n] in
theorem frozen_cut_pos (hG : ∀ k, Kernel (G k)) (k : ℕ) : (cut e k (frozen e c p G k)).PosSemidef := by
  have h : cut e k (frozen e c p G k) = Matrix.of fun a b =>
      if k ≤ e a ∧ k ≤ e b then c a * c b * G k (p a) (p b) else 0 := by
    ext a b
    simp only [cut,frozen,of_apply]
    by_cases h₁ : k ≤ e a <;> by_cases h₂ : k ≤ e b <;> simp [h₁,h₂]
  rw [h]
  refine posSemidef_iff.mpr ⟨?_,fun z => ?_⟩
  · ext a b
    simp only [of_apply,conjTranspose_apply,star_trivial]
    rw [(hG k).1 (p b) (p a)]
    by_cases h₁ : k ≤ e a <;> by_cases h₂ : k ≤ e b <;>
      simp [h₁,h₂,mul_comm (c a) (c b)]
  · have h := (hG k).2 n p fun a => if k ≤ e a then c a * z a else 0
    refine h.trans (le_of_eq ?_)
    simp only [dotProduct,mulVec,of_apply,mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases h₁ : k ≤ e a <;> by_cases h₂ : k ≤ e b <;> simp [h₁,h₂]
    ring

omit [Fintype n] [DecidableEq n] in
/-- The frozen table as its initial value, the changes and the losses. -/
theorem frozen_eq {K : ℕ} (hs : ∀ k < K, ∀ x y, G (k+1) x y - G k x y = P k x y - Λ k x y) {s : ℕ}
    (h : s ≤ K) : frozen e c p G s = frozen e c p G 0 + ∑ k ∈ range s, lift e c p k (P k) -
      ∑ k ∈ range s, lift e c p k (Λ k) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h₁ : (fun x y => G (s+1) x y - G s x y) = fun x y => P s x y - Λ s x y :=
      funext fun x => funext fun y => hs s (by omega) x y
    rw [frozen_succ,ih (by omega),h₁,lift_sub,sum_range_succ,sum_range_succ]
    abel

/-- The accumulated losses are bounded by a matrix which bounds the table without losses on the
rows and columns which are alive. -/
theorem loss_norm_le {K : ℕ} (hG : ∀ k, Kernel (G k)) (hΛ : ∀ k, Kernel (Λ k))
    (hs : ∀ k < K, ∀ x y, G (k+1) x y - G k x y = P k x y - Λ k x y) {C : Matrix n n ℝ}
    (hC : C.PosSemidef) (h : ∀ s ≤ K, Below (cut e s (frozen e c p G 0 +
      ∑ k ∈ range s, lift e c p k (P k))) (cut e s C)) :
    norm 4 (∑ k ∈ range K, lift e c p k (Λ k)) ≤ 8 * norm 4 C := by
  let D : ℕ → Matrix n n ℝ := fun t => if t = 0 then 0 else lift e c p (t-1) (Λ (t-1))
  have hsum (s : ℕ) : ∑ t ∈ range (s+1), D t = ∑ k ∈ range s, lift e c p k (Λ k) := by
    rw [sum_range_succ']
    simp [D]
  rw [← hsum K]
  refine norm_four_sum_le (e := e) (H := fun s => frozen e c p G 0 +
    ∑ k ∈ range s, lift e c p k (P k)) (fun t _ => ?_) (fun t _ i j hij => ?_) hC (fun s hs' => ?_) h
  · simp only [D]
    split_ifs
    · exact PosSemidef.zero
    · exact lift_pos (hΛ _) _
  · simp only [D] at hij
    split_ifs at hij with h₀
    · simp at hij
    · simp only [lift,of_apply] at hij
      split_ifs at hij with h₁
      · omega
      · exact absurd rfl hij
  · rw [hsum s,← frozen_eq hs hs']
    exact frozen_cut_pos hG s

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
