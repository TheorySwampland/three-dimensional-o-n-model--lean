module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Frozen
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Triangle.Result

/-! The rising rows of the noise in the fourth Schatten norm, positive/controller.md, the
section on the rows which go on. The rows are bounded by the frozen matrix, cut to the entries
whose row ends before the column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset Matrix

namespace Schatten

variable {l m n : Type} [Fintype l] [Fintype m] [Fintype n] [DecidableEq n]

/-- A matrix with smaller values on every vector has a smaller norm. -/
theorem norm_le_of_values {p c : ℝ} (hp : 2 ≤ p) (hc : 0 ≤ c) {N : Matrix l n ℝ} {M : Matrix m n ℝ}
    (h : ∀ z : n → ℝ, (N *ᵥ z) ⬝ᵥ (N *ᵥ z) ≤ c * ((M *ᵥ z) ⬝ᵥ (M *ᵥ z))) :
    norm p N ≤ √c * norm p M := by
  have hp' : 1 ≤ p/2 := by linarith
  have h₁ : Below (Nᵀ * N) ((√c • M)ᵀ * (√c • M)) := by
    refine (below_iff (posSemidef_transpose_mul N).isHermitian
      (posSemidef_transpose_mul _).isHermitian).mpr fun z => ?_
    rw [dot_transpose_mul,dot_transpose_mul,smul_mulVec,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,← mul_assoc,Real.mul_self_sqrt hc]
    exact h z
  have h₂ := norm_mono hp' (posSemidef_transpose_mul N) h₁
  rw [norm_transpose_mul_self hp',norm_transpose_mul_self hp',mul_div_cancel₀ p two_ne_zero,
    norm_smul (by linarith),abs_of_nonneg (Real.sqrt_nonneg c)] at h₂
  exact (pow_le_pow_iff_left₀ (norm_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _)
    (norm_nonneg _ _)) two_ne_zero).mp h₂

end Schatten

namespace Endpoint

variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] {K m J : ℕ}
  {site : Fin K → V}

/-- The rising rows for a family of columns. -/
def riseMatrix (site : Fin K → V) (m : ℕ) (A : ℝ) (L T : ℕ) (H : V → ℕ) (v : ℝ) (s : Fin K → ℝ)
    (I : Option (Set V)) (Φ : ℕ → (r : ℕ) → (Fin r → V) → B → ℝ) :
    Matrix (Fin K × Cell J K V) B ℝ :=
  Matrix.of fun p b => riseRow site m A L T H v s I (fun k r x => Φ k r x b) p.1 p.2

/-- The frozen rows for a family of columns. -/
def frozenMatrix (site : Fin K → V) (m : ℕ) (A : ℝ) (L T : ℕ) (H : V → ℕ) (v : ℝ)
    (I : Option (Set V)) (Φ : ℕ → (r : ℕ) → (Fin r → V) → B → ℝ) : Matrix (Cell J K V) B ℝ :=
  Matrix.of fun a b => frozenRow site m A L T H v I (fun k r x => Φ k r x b) a

theorem riseMatrix_norm {A : ℝ} {L T : ℕ} (hL : 1 ≤ L) (H : V → ℕ) {v : ℝ} (hv : 0 < v)
    (hm : ∀ x, count site x K ≤ m) (hJ : J ≤ 2*m) {τ : ℝ} (hτ : 0 ≤ τ)
    {s : Fin K → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ τ/m) (I : Option (Set V))
    {Φ : ℕ → (r : ℕ) → (Fin r → V) → B → ℝ}
    (hΦ : ∀ k r (π : Equiv.Perm (Fin r)) y b, Φ k r (y ∘ π) b = Φ k r y b) {p : ℝ} (hp : 2 ≤ p) :
    Schatten.norm p (riseMatrix (J := J) site m A L T H v s I Φ) ≤
      √(16 * Real.exp 1 * τ * v^2) * Schatten.norm p (frozenMatrix (J := J) site m A L T H v I Φ) := by
  refine Schatten.norm_le_of_values hp (by positivity) fun z => ?_
  have h := riseRow_le (J := J) (A := A) (T := T) hL H hv hm hJ hτ hs I (φ := fun k r x => ∑ b, Φ k r x b * z b)
    fun k r π y => by simp only [hΦ]
  have h₁ (k : Fin K) (a : Cell J K V) : (riseMatrix (J := J) site m A L T H v s I Φ *ᵥ z) (k,a) =
      riseRow site m A L T H v s I (fun k r x => ∑ b, Φ k r x b * z b) k a := by
    simp only [mulVec,dotProduct,riseMatrix,of_apply,riseRow]
    split_ifs
    · rw [mul_sum]
      exact sum_congr rfl fun b _ => by ring
    · simp
  have h₂ (a : Cell J K V) : (frozenMatrix (J := J) site m A L T H v I Φ *ᵥ z) a =
      frozenRow site m A L T H v I (fun k r x => ∑ b, Φ k r x b * z b) a := by
    simp only [mulVec,dotProduct,frozenMatrix,of_apply,frozenRow]
    split_ifs
    · rw [mul_sum]
      exact sum_congr rfl fun b _ => by ring
    · simp
  rw [dotProduct,dotProduct,Fintype.sum_prod_type]
  simp only [h₁,h₂,← sq]
  exact h

/-- The frozen matrix of a symmetric family of pair tables. The entry is taken at the earlier
endpoint. -/
def pairMatrix (site : Fin K → V) (m : ℕ) (A : ℝ) (L T : ℕ) (H : V → ℕ) (v : ℝ)
    (G : ℕ → (r : ℕ) → (Fin r → V) → (r' : ℕ) → (Fin r' → V) → ℝ) :
    Matrix (Cell J K V) (Cell J K V) ℝ :=
  Matrix.of fun a b => coef site m A L T H v a * (coef site m A L T H v b *
    G (min a.2.2.val b.2.2.val) a.1 a.2.1 b.1 b.2.1)

open scoped Classical in
/-- The labels of the rows and of the columns. -/
def markedMatrix (I I' : Option (Set V)) (M : Matrix (Cell J K V) (Cell J K V) ℝ) :
    Matrix (Cell J K V) (Cell J K V) ℝ :=
  Matrix.of fun a b => if Marked I a.2.1 ∧ Marked I' b.2.1 then M a b else 0

open scoped Classical in
/-- The rising rows of the pair tables are bounded by the frozen matrix with the same labels. -/
theorem rise_pair_norm {A : ℝ} {L T : ℕ} (hL : 1 ≤ L) (H : V → ℕ) {v : ℝ} (hv : 0 < v)
    (hm : ∀ x, count site x K ≤ m) (hJ : J ≤ 2*m) {τ : ℝ} (hτ : 0 ≤ τ)
    {s : Fin K → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ τ/m) (I I' : Option (Set V))
    {G : ℕ → (r : ℕ) → (Fin r → V) → (r' : ℕ) → (Fin r' → V) → ℝ}
    (hG : ∀ k r (π : Equiv.Perm (Fin r)) y r' y', G k r (y ∘ π) r' y' = G k r y r' y') :
    Schatten.norm 4 (riseMatrix (J := J) site m A L T H v s I fun k r x (b : Cell J K V) =>
      if k < b.2.2.val ∧ Marked I' b.2.1 then coef site m A L T H v b * G k r x b.1 b.2.1 else 0) ≤
      √2 * √(16 * Real.exp 1 * τ * v^2) *
        Schatten.norm 4 (markedMatrix I I' (pairMatrix (J := J) site m A L T H v G)) := by
  refine (riseMatrix_norm hL H hv hm hJ hτ hs I (fun k r π y b => by simp only [hG])
    (by norm_num)).trans ?_
  have h : frozenMatrix (J := J) site m A L T H v I (fun k r x (b : Cell J K V) =>
      if k < b.2.2.val ∧ Marked I' b.2.1 then coef site m A L T H v b * G k r x b.1 b.2.1 else 0) =
        Schatten.mask (fun a b : Cell J K V => a.2.2 < b.2.2)
          (markedMatrix I I' (pairMatrix (J := J) site m A L T H v G)) := by
    ext a b
    simp only [frozenMatrix,frozenRow,Schatten.mask,markedMatrix,pairMatrix,of_apply]
    by_cases h₁ : a.2.2 < b.2.2
    · have h₂ : a.2.2.val < b.2.2.val := h₁
      rw [ite_eq_left h₁,min_eq_left h₂.le]
      by_cases h₃ : Marked I a.2.1 <;> by_cases h₄ : Marked I' b.2.1 <;> simp [h₂,h₃,h₄]
    · have h₂ : ¬ a.2.2.val < b.2.2.val := h₁
      simp [h₁,h₂]
  rw [h]
  have h₁ := (Schatten.triangular_low (p := 4) (by norm_num) le_rfl).2
    (Schatten.nested_lt (α := (Fin (K+1))ᵒᵈ) (fun b : Cell J K V => OrderDual.toDual b.2.2)
      fun a : Cell J K V => OrderDual.toDual a.2.2)
    (markedMatrix I I' (pairMatrix (J := J) site m A L T H v G))
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg (16 * Real.exp 1 * τ * v^2))
  refine h₂.trans (le_of_eq (by ring))

end Endpoint

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
