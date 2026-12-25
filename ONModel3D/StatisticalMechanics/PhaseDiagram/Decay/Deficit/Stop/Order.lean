module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Corner
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Rectangle

/-! A positive matrix on tables of all orders is bounded by its blocks of single orders, and the
endpoints do not enlarge a block, positive/controller.md, the section on the start. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset Matrix

namespace Schatten

variable {k n τ : Type} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n] [Fintype τ]
  [DecidableEq τ] {p : ℝ}

open scoped MatrixOrder in
/-- The root of the norm of a positive matrix is at most the sum of the roots of the blocks. -/
theorem norm_le_sum_part (hp : 1 ≤ p) {A : Matrix n n ℝ} (hA : A.PosSemidef) (l : n → τ) :
    norm p A ^ (1/2 : ℝ) ≤ ∑ t, norm p (rowPart l t (columnPart l t A)) ^ (1/2 : ℝ) := by
  obtain ⟨W,hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hW' : A = Wᵀ * W := by
    rw [hW,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
  have h₁ (M : Matrix n n ℝ) : norm p (Mᵀ * M) ^ (1/2 : ℝ) = norm (2*p) M := by
    rw [norm_transpose_mul_self hp,← Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _ _)]
  have h₂ : W = ∑ t, columnPart l t W := by
    ext x y
    rw [Matrix.sum_apply]
    simp [columnPart_apply]
  have h₃ (t : τ) : norm p (rowPart l t (columnPart l t A)) ^ (1/2 : ℝ) =
      norm (2*p) (columnPart l t W) := by
    rw [hW',← gram_columnPart,h₁]
  simp only [h₃]
  rw [hW',h₁]
  conv_lhs => rw [h₂]
  exact norm_sum_le (by linarith) _ _

theorem norm_sandwich_le (hp : 1 < p) {V : Matrix k n ℝ} (hV : top V ≤ 1) (N : Matrix k k ℝ) :
    norm p (Vᵀ * N * V) ≤ norm p N := by
  have h₁ := norm_mul_top_le hp (Vᵀ * N) V
  have h₂ := norm_mul_le_top hp Vᵀ N
  rw [top_transpose] at h₂
  have h₃ := norm_nonneg p N
  have h₄ := norm_nonneg p (Vᵀ * N)
  exact (h₁.trans (mul_le_of_le_one_right h₄ hV)).trans
    (h₂.trans (mul_le_of_le_one_left h₃ hV))

end Schatten

namespace Endpoint

variable {V Y : Type} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y] {K J : ℕ} {p : ℝ}

/-- The tables of one order with the weights of the endpoints. -/
def lay (r : Fin (J+1)) (j : Y → Fin r → V) (c : Y → Fin (K+1) → ℝ) : Matrix Y (Cell J K V) ℝ :=
  Matrix.of fun y a => if a = ⟨r,(j y,a.2.2)⟩ then c y a.2.2 else 0

omit [Fintype Y] [DecidableEq Y] in
theorem sum_lay (r : Fin (J+1)) (j : Y → Fin r → V) (c : Y → Fin (K+1) → ℝ) (y : Y)
    (f : Cell J K V → ℝ) : ∑ a, lay r j c y a * f a = ∑ e, c y e * f ⟨r,(j y,e)⟩ := by
  refine (Fintype.sum_of_injective (fun e : Fin (K+1) => (⟨r,(j y,e)⟩ : Cell J K V)) ?_ _ _ ?_ ?_).symm
  · intro e e' h
    simpa using h
  · intro a ha
    rw [lay,of_apply,ite_eq_right,zero_mul]
    exact fun h => ha ⟨a.2.2,h.symm⟩
  · intro e
    simp [lay]

theorem top_lay_le (r : Fin (J+1)) {j : Y → Fin r → V} (hj : Function.Injective j)
    {c : Y → Fin (K+1) → ℝ} (hc : ∀ y, ∑ e, c y e ^ 2 ≤ 1) : Schatten.top (lay r j c) ≤ 1 := by
  rw [← Schatten.top_transpose]
  refine Schatten.top_le_of_dot zero_le_one fun x => ?_
  rw [← Schatten.dot_transpose_mul,transpose_transpose,one_pow,one_mul]
  refine sum_le_sum fun y _ => ?_
  have h₁ : ((lay r j c * (lay r j c)ᵀ) *ᵥ x) y = (∑ e, c y e ^ 2) * x y := by
    rw [mulVec,dotProduct,sum_eq_single_of_mem y (mem_univ y)]
    · congr 1
      rw [Matrix.mul_apply]
      simp only [transpose_apply]
      rw [sum_lay]
      exact sum_congr rfl fun e _ => by simp [lay,sq]
    · intro y' _ hy
      rw [Matrix.mul_apply]
      simp only [transpose_apply]
      rw [sum_lay,sum_eq_zero,zero_mul]
      intro e _
      have h₂ : j y ≠ j y' := fun h => hy (hj h.symm)
      simp [lay,h₂]
  rw [h₁]
  nlinarith [mul_self_nonneg (x y),hc y]

omit [Fintype V] in
/-- A matrix on the cells of a family of tables is the matrix of the tables, spread over the
endpoints. -/
theorem lay_eq {M : Matrix (Cell J K V) (Cell J K V) ℝ} (r : Fin (J+1)) {j : Y → Fin r → V}
    (hj : Function.Injective j) {c : Y → Fin (K+1) → ℝ} (N : Matrix Y Y ℝ)
    (h : ∀ y y' e e', M ⟨r,(j y,e)⟩ ⟨r,(j y',e')⟩ = c y e * N y y' * c y' e')
    (h₁ : ∀ a b, M a b ≠ 0 → (∃ y e, a = ⟨r,(j y,e)⟩) ∧ ∃ y e, b = ⟨r,(j y,e)⟩) :
    M = (lay r j c)ᵀ * N * lay r j c := by
  have hz (a : Cell J K V) (ha : ∀ y e, a ≠ ⟨r,(j y,e)⟩) (y : Y) : lay r j c y a = 0 := by
    rw [lay,of_apply,ite_eq_right (ha y _)]
  have hy (y y' : Y) (e : Fin (K+1)) : lay r j c y' ⟨r,(j y,e)⟩ = if y' = y then c y e else 0 := by
    by_cases h₄ : y' = y
    · subst h₄
      simp [lay]
    · have h₅ : j y ≠ j y' := fun h => h₄ (hj h.symm)
      simp [lay,h₄,h₅]
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply,transpose_apply]
  by_cases ha : ∃ y e, a = ⟨r,(j y,e)⟩
  · by_cases hb : ∃ y e, b = ⟨r,(j y,e)⟩
    · obtain ⟨y,e,rfl⟩ := ha
      obtain ⟨y',e',rfl⟩ := hb
      simp only [hy,h,ite_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
    · have hb' (y : Y) (e) : b ≠ ⟨r,(j y,e)⟩ := fun h => hb ⟨y,e,h⟩
      simp only [hz b hb',mul_zero,sum_const_zero]
      exact by_contra fun h₂ => hb (h₁ a b h₂).2
  · have ha' (y : Y) (e) : a ≠ ⟨r,(j y,e)⟩ := fun h => ha ⟨y,e,h⟩
    simp only [hz a ha',zero_mul,sum_const_zero]
    exact by_contra fun h₂ => ha (h₁ a b h₂).1

/-- A block of one order is bounded by the matrix of the tables without the endpoints. -/
theorem order_norm (hp : 1 < p) {M : Matrix (Cell J K V) (Cell J K V) ℝ} (r : Fin (J+1))
    {j : Y → Fin r → V} (hj : Function.Injective j) {c : Y → Fin (K+1) → ℝ}
    (hc : ∀ y, ∑ e, c y e ^ 2 ≤ 1) (N : Matrix Y Y ℝ)
    (h : ∀ y y' e e', M ⟨r,(j y,e)⟩ ⟨r,(j y',e')⟩ = c y e * N y y' * c y' e')
    (h₁ : ∀ x e b, M ⟨r,(x,e)⟩ b ≠ 0 → ∃ y, j y = x) (h₂ : ∀ x e a, M a ⟨r,(x,e)⟩ ≠ 0 → ∃ y, j y = x) :
    Schatten.norm p (Schatten.rowPart (fun a : Cell J K V => a.1) r
      (Schatten.columnPart (fun a : Cell J K V => a.1) r M)) ≤ Schatten.norm p N := by
  rw [lay_eq r hj (c := c) N (M := Schatten.rowPart (fun a : Cell J K V => a.1) r
    (Schatten.columnPart (fun a : Cell J K V => a.1) r M))]
  · exact Schatten.norm_sandwich_le hp (top_lay_le r hj hc) N
  · intro y y' e e'
    rw [Schatten.rowPart_apply,Schatten.columnPart_apply,ite_eq_left rfl,ite_eq_left rfl,h]
  · intro a b hab
    rw [Schatten.rowPart_apply,Schatten.columnPart_apply] at hab
    obtain ⟨ha,hab₁⟩ := ite_ne_right_iff.mp hab
    obtain ⟨hb,hab₂⟩ := ite_ne_right_iff.mp hab₁
    obtain ⟨ra,xa,ea⟩ := a
    obtain ⟨rb,xb,eb⟩ := b
    simp only at ha hb
    subst ha
    subst hb
    obtain ⟨y,rfl⟩ := h₁ _ _ _ hab₂
    obtain ⟨y',rfl⟩ := h₂ _ _ _ hab₂
    exact ⟨⟨y,ea,rfl⟩,y',eb,rfl⟩

end Endpoint

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
