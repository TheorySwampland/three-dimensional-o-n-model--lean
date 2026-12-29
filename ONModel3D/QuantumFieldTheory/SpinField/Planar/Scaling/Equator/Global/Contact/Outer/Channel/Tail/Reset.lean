module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Target
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Adjoin the normalized uniform amplitude after discarding high digits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail

open Matrix
open scoped Kronecker

variable {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

def uniformEmbedding (A B : Type) [Fintype B] [DecidableEq A] : Matrix (A × B) A ℝ :=
  .of fun x a => if x.1 = a then Real.sqrt ((Fintype.card B : ℝ)⁻¹) else 0

variable (A B) in
def attachUniform [Nonempty B] : Channel A (A × B) where
  n := 1
  op _ := uniformEmbedding A B
  total := by
    rw [Fin.sum_univ_one]
    ext a a'
    simp only [Matrix.mul_apply, transpose_apply, uniformEmbedding, Matrix.of_apply,
      Fintype.sum_prod_type_right]
    by_cases h : a = a'
    · subst a'
      have hc : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp [-Real.sqrt_inv, mul_ite, Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _)), hc]
    · simp [mul_ite, h, Ne.symm h]

theorem attachUniform_entry [Nonempty B] (M : Matrix A A ℝ) (x y : A × B) :
    ((attachUniform A B).map M) x y = M x.1 y.1 / Fintype.card B := by
  change (∑ _ : Fin 1, (uniformEmbedding A B * M * (uniformEmbedding A B)ᵀ) x y) = _
  rw [Fin.sum_univ_one]
  simp only [Matrix.mul_apply, transpose_apply, uniformEmbedding, Matrix.of_apply]
  rw [Finset.sum_eq_single y.1]
  · rw [Finset.sum_eq_single x.1]
    · simp only [ite_true]
      rw [show Real.sqrt ((Fintype.card B : ℝ)⁻¹) * M x.1 y.1 *
          Real.sqrt ((Fintype.card B : ℝ)⁻¹) =
          M x.1 y.1 * (Real.sqrt ((Fintype.card B : ℝ)⁻¹) ^ 2) by ring,
        Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _)), div_eq_mul_inv]
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

private theorem discardUniform_entry (M : Matrix (A × B) (A × B) ℝ) (a a' : A) :
    ((discardRecord A B).map M) a a' = ∑ b, M (a,b) (a',b) := by
  let e := (Fintype.equivFin B).symm
  let D (b : B) : Matrix A (A × B) ℝ := discardOp b
  rw [map, Matrix.sum_apply]
  change (∑ i : Fin (Fintype.card B),
    (D (e i) * M * (D (e i))ᵀ) a a') = _
  rw [e.sum_comp (fun b => (D b * M * (D b)ᵀ) a a')]
  apply Finset.sum_congr rfl
  intro b _
  simp [D, discardOp, Matrix.mul_apply, ite_mul, mul_ite]

variable (A B) in
def resetUniform [Nonempty B] : Channel (A × B) (A × B) :=
  (attachUniform A B).comp (discardRecord A B)

theorem resetUniform_entry [Nonempty B] (M : Matrix (A × B) (A × B) ℝ) (x y : A × B) :
    ((resetUniform A B).map M) x y = (∑ b, M (x.1,b) (y.1,b)) / Fintype.card B := by
  rw [resetUniform, map_comp, attachUniform_entry, discardUniform_entry]

theorem reset_uniformized [Nonempty B] (p : Matrix (A × B) E ℝ) :
    let G := (uniformized p).map Real.sqrt
    (resetUniform A B).map (G * Gᵀ) = G * Gᵀ := by
  intro G
  ext x y
  rw [resetUniform_entry]
  let c := (G * Gᵀ) x y
  have he (b : B) : (G * Gᵀ) (x.1,b) (y.1,b) = c := by
    simp only [G, Matrix.mul_apply, transpose_apply, Matrix.map_apply, uniformized, Matrix.of_apply, c]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_comm, mul_div_cancel_right₀ _ hc]

theorem close_reset [Nonempty B] {p : Matrix (A × B) E ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hp : ∀ x z, 0 ≤ p x z) (hn : ∑ z, ∑ x, p x z = 1)
    (h : ∀ a z b b', p (a,b) z ≤ Real.exp (2*d) * p (a,b') z) :
    let ρ := p.map Real.sqrt * (p.map Real.sqrt)ᵀ
    Close (8*d) ρ ((resetUniform A B).map ρ) := by
  intro ρ
  have h₁ := uniform_gram hd hp hn h
  have h₂ := h₁.map (show 0 ≤ 4*d by positivity) (resetUniform A B)
  rw [reset_uniformized] at h₂
  have h₃ : Close (4*d) ((uniformized p).map Real.sqrt * ((uniformized p).map Real.sqrt)ᵀ)
      ((resetUniform A B).map ρ) := by
    intro X
    have hh := h₂ X
    simp only [Matrix.sub_mul, trace_sub] at hh ⊢
    rwa [abs_sub_comm]
  exact (h₁.trans h₃).mono (le_of_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail
end
