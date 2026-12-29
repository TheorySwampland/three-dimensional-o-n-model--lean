module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tensor

/-! Compose finite channels and use finite equivalences to rename coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix
open scoped Kronecker

variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F] [DecidableEq A] [DecidableEq B] [DecidableEq C]
  [DecidableEq D] [DecidableEq E] [DecidableEq F]

def comp (d : Channel B C) (c : Channel A B) : Channel A C where
  n := Fintype.card (Fin d.n × Fin c.n)
  op m := d.op (pairIndex d.n c.n m).1 * c.op (pairIndex d.n c.n m).2
  total := by
    rw [(pairIndex d.n c.n).sum_comp (fun m => (d.op m.1 * c.op m.2)ᵀ * (d.op m.1 * c.op m.2)),
      Fintype.sum_prod_type_right]
    have he (j : Fin c.n) :
        (∑ k, (d.op k * c.op j)ᵀ * (d.op k * c.op j)) = (c.op j)ᵀ * c.op j := by
      simp only [transpose_mul]
      simp_rw [show ∀ k : Fin d.n, (c.op j)ᵀ * (d.op k)ᵀ * (d.op k * c.op j) =
        ((c.op j)ᵀ * ((d.op k)ᵀ * d.op k)) * c.op j from fun _ => by simp only [Matrix.mul_assoc]]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, d.total, Matrix.mul_one]
    simp only [he, c.total]

theorem map_comp (d : Channel B C) (c : Channel A B) (ρ : Matrix A A ℝ) :
    (d.comp c).map ρ = d.map (c.map ρ) := by
  unfold map
  change (∑ m, (d.op (pairIndex d.n c.n m).1 * c.op (pairIndex d.n c.n m).2) * ρ *
    (d.op (pairIndex d.n c.n m).1 * c.op (pairIndex d.n c.n m).2)ᵀ) = _
  rw [(pairIndex d.n c.n).sum_comp (fun m => (d.op m.1 * c.op m.2) * ρ *
    (d.op m.1 * c.op m.2)ᵀ), Fintype.sum_prod_type]
  simp only [transpose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

def mapLinear (c : Channel A B) : Matrix A A ℝ →ₗ[ℝ] Matrix B B ℝ where
  toFun := c.map
  map_add' R S := by simp only [map, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' r R := by simp only [map, Matrix.mul_smul, Matrix.smul_mul,
    Finset.smul_sum, RingHom.id_apply]

omit [DecidableEq B] [Fintype B] in
private theorem linear_ext_tensor {L R : Matrix (A × C) (A × C) ℝ →ₗ[ℝ] Matrix B B ℝ}
    (h : ∀ X : Matrix A A ℝ, ∀ Y : Matrix C C ℝ, L (X ⊗ₖ Y) = R (X ⊗ₖ Y)) :
    L = R := by
  apply LinearMap.ext
  intro X
  conv_lhs => rw [matrix_eq_sum_single X]
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simpa only [single_kronecker_single, mul_one] using
    h (single i.1 j.1 (X i j)) (single i.2 j.2 1)

theorem map_tensor_comp (c₁ : Channel A B) (c₂ : Channel C D)
    (d₁ : Channel B E) (d₂ : Channel D F) (ρ : Matrix (A × C) (A × C) ℝ) :
    ((d₁.comp c₁).tensor (d₂.comp c₂)).map ρ = (d₁.tensor d₂).map ((c₁.tensor c₂).map ρ) := by
  have h : ((d₁.comp c₁).tensor (d₂.comp c₂)).mapLinear =
      (d₁.tensor d₂).mapLinear.comp (c₁.tensor c₂).mapLinear := by
    apply linear_ext_tensor
    intro X Y
    change ((d₁.comp c₁).tensor (d₂.comp c₂)).map (X ⊗ₖ Y) =
      (d₁.tensor d₂).map ((c₁.tensor c₂).map (X ⊗ₖ Y))
    simp only [map_tensor, map_comp]
  exact DFunLike.congr_fun h ρ

def ofEquiv (e : A ≃ B) : Channel A B where
  n := 1
  op _ := .of fun b a => if b = e a then 1 else 0
  total := by
    rw [Fin.sum_univ_one]
    ext a a'
    rw [Matrix.mul_apply]
    by_cases h : a = a'
    · subst a'
      simp [mul_ite]
    · simp [mul_ite, h, Ne.symm h]

theorem map_ofEquiv (e : A ≃ B) (ρ : Matrix A A ℝ) :
    (ofEquiv e).map ρ = Matrix.reindex e e ρ := by
  let P : Matrix B A ℝ := .of fun b a => if b = e a then 1 else 0
  change (∑ _ : Fin 1, P * ρ * Pᵀ) = _
  rw [Fin.sum_univ_one]
  ext a b
  simp [P, Matrix.mul_apply, Matrix.reindex_apply, ← e.symm_apply_eq, ite_mul, mul_ite]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
