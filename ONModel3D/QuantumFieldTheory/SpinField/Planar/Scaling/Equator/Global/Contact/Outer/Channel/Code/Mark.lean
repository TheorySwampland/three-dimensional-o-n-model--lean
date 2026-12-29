module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Pair
public import Mathlib.Analysis.Real.Sqrt

/-! Stochastic changes of a classical register keep the quantum index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix
open scoped Kronecker

variable {I J U V W Z : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype W] [Fintype Z] [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V]
  [DecidableEq W] [DecidableEq Z]

omit [Fintype U] in
private theorem transition_effect (u : U) (v : V) {s : ℝ} (hs : 0 ≤ s) :
    ((1 : Matrix I I ℝ) ⊗ₖ single v u (Real.sqrt s))ᵀ *
      ((1 : Matrix I I ℝ) ⊗ₖ single v u (Real.sqrt s)) =
      s • ((1 : Matrix I I ℝ) ⊗ₖ single u u 1) := by
  simp only [← kroneckerMap_transpose, transpose_one, transpose_single, ← mul_kronecker_mul,
    single_mul_single_same, Real.mul_self_sqrt hs, ← kronecker_smul,
    smul_single, smul_eq_mul, mul_one]

def stochasticRecord (K : V → U → ℝ) (hn : ∀ v u, 0 ≤ K v u)
    (hr : ∀ u, ∑ v, K v u = 1) : Channel (I × U) (I × V) where
  n := Fintype.card (V × U)
  op m := (1 : Matrix I I ℝ) ⊗ₖ single ((Fintype.equivFin (V × U)).symm m).1
    ((Fintype.equivFin (V × U)).symm m).2
    (Real.sqrt (K ((Fintype.equivFin (V × U)).symm m).1 ((Fintype.equivFin (V × U)).symm m).2))
  total := by
    let e := (Fintype.equivFin (V × U)).symm
    simp_rw [transition_effect _ _ (hn _ _)]
    rw [e.sum_comp (fun p => K p.1 p.2 • ((1 : Matrix I I ℝ) ⊗ₖ single p.2 p.2 1)),
      Fintype.sum_prod_type_right]
    simp only [← Finset.sum_smul, hr, one_smul]
    have he : (∑ u : U, (1 : Matrix I I ℝ) ⊗ₖ single u u (1 : ℝ)) =
        (1 : Matrix I I ℝ) ⊗ₖ (∑ u : U, single u u (1 : ℝ)) := by
      ext ⟨i,u⟩ ⟨j,v⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
    rw [he, Matrix.sum_single_one, one_kronecker_one]

omit [Fintype V] in
private theorem transition_on_register (u k : U) (v : V) (s : ℝ) :
    ((1 : Matrix I I ℝ) ⊗ₖ single v u s) * recordMatrix k (1 : Matrix I I ℝ) =
      if u = k then s • recordMatrix v (1 : Matrix I I ℝ) else 0 := by
  ext ⟨i,w⟩ j
  by_cases h : u = k
  · subst k
    simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      recordMatrix, register, single, Matrix.one_apply, ite_mul, mul_ite, eq_comm]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      recordMatrix, register, single, Matrix.one_apply, ite_mul, mul_ite, h]

private def embedding (u : U) (w : W) :
    Matrix ((I × U) × (J × W)) (I × J) ℝ :=
  recordMatrix u (1 : Matrix I I ℝ) ⊗ₖ recordMatrix w (1 : Matrix J J ℝ)

omit [Fintype V] [Fintype Z] in
private theorem transition_pair_term (u k : U) (w l : W) (v : V) (z : Z)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (M : Matrix (I × J) (I × J) ℝ) :
    let L : Matrix ((I × V) × (J × Z)) ((I × U) × (J × W)) ℝ :=
      ((1 : Matrix I I ℝ) ⊗ₖ single v u (Real.sqrt s)) ⊗ₖ
      ((1 : Matrix J J ℝ) ⊗ₖ single z w (Real.sqrt t))
    (L * embedding (I := I) (J := J) k l * M * (L * embedding (I := I) (J := J) k l)ᵀ) =
      if u = k ∧ w = l then embedding v z * ((s * t) • M) * (embedding v z)ᵀ else 0 := by
  dsimp [embedding]
  rw [← mul_kronecker_mul, transition_on_register, transition_on_register]
  rcases eq_or_ne u k with rfl | h₁ <;> rcases eq_or_ne w l with rfl | h₂
  · simp only [ite_true, true_and, smul_kronecker, kronecker_smul, smul_smul,
      Matrix.smul_mul, Matrix.mul_smul, transpose_smul]
    rw [mul_mul_mul_comm _ _ _ _, Real.mul_self_sqrt hs, Real.mul_self_sqrt ht, mul_comm t s]
  · simp [h₂]
  · simp [h₁]
  · simp [h₁, h₂]

private theorem stochastic_on_block
    (K : V → U → ℝ) (L : Z → W → ℝ)
    (hK : ∀ v u, 0 ≤ K v u) (hL : ∀ z w, 0 ≤ L z w)
    (hKu : ∀ u, ∑ v, K v u = 1) (hLw : ∀ w, ∑ z, L z w = 1)
    (u : U) (w : W) (M : Matrix (I × J) (I × J) ℝ) :
    ((stochasticRecord (I := I) K hK hKu).tensor (stochasticRecord (I := J) L hL hLw)).map
      (embedding u w * M * (embedding u w)ᵀ) =
        ∑ v, ∑ z, embedding v z * ((K v u * L z w) • M) * (embedding v z)ᵀ := by
  let a := stochasticRecord (I := I) K hK hKu
  let b := stochasticRecord (I := J) L hL hLw
  let e := pairIndex a.n b.n
  let f i j := a.op i ⊗ₖ b.op j
  let T (F : Matrix ((I × V) × (J × Z)) ((I × U) × (J × W)) ℝ) :=
    (F * embedding (I := I) (J := J) u w) * M * (F * embedding (I := I) (J := J) u w)ᵀ
  have h : (a.tensor b).map (embedding u w * M * (embedding u w)ᵀ) =
      ∑ m, T (f (e m).1 (e m).2) := by
    simp only [map, tensor, T, f, e, transpose_mul, Matrix.mul_assoc]
    rfl
  rw [h, e.sum_comp (fun m => T (f m.1 m.2)), Fintype.sum_prod_type]
  let ea := (Fintype.equivFin (V × U)).symm
  let eb := (Fintype.equivFin (Z × W)).symm
  let X (p : V × U) : Matrix (I × V) (I × U) ℝ :=
    (1 : Matrix I I ℝ) ⊗ₖ single p.1 p.2 (Real.sqrt (K p.1 p.2))
  let Y (q : Z × W) : Matrix (J × Z) (J × W) ℝ :=
    (1 : Matrix J J ℝ) ⊗ₖ single q.1 q.2 (Real.sqrt (L q.1 q.2))
  change (∑ i, ∑ j, T (X (ea i) ⊗ₖ Y (eb j))) = _
  simp_rw [show ∀ i, (∑ j, T (X (ea i) ⊗ₖ Y (eb j))) =
    ∑ q, T (X (ea i) ⊗ₖ Y q) from fun i => eb.sum_comp (fun q => T (X (ea i) ⊗ₖ Y q))]
  rw [ea.sum_comp (fun p => ∑ q, T (X p ⊗ₖ Y q))]
  simp only [Fintype.sum_prod_type, T, X, Y, transition_pair_term _ _ _ _ _ _ (hK _ _) (hL _ _)]
  simp [ite_and, Finset.sum_ite_irrel]

theorem stochastic_blocks (K : V → U → ℝ) (L : Z → W → ℝ)
    (hK : ∀ v u, 0 ≤ K v u) (hL : ∀ z w, 0 ≤ L z w)
    (hKu : ∀ u, ∑ v, K v u = 1) (hLw : ∀ w, ∑ z, L z w = 1)
    (H : U × W → Matrix (I × J) (I × J) ℝ) :
    ((stochasticRecord (I := I) K hK hKu).tensor (stochasticRecord (I := J) L hL hLw)).map
        (registeredBlocks (fun _ => 1) (fun _ => 1) H) =
      registeredBlocks (fun _ => 1) (fun _ => 1)
        (fun vz => ∑ u, ∑ w, (K vz.1 u * L vz.2 w) • H (u,w)) := by
  change ((stochasticRecord (I := I) K hK hKu).tensor
    (stochasticRecord (I := J) L hL hLw)).mapLinear (registeredBlocks _ _ H) = _
  simp only [registeredBlocks, map_sum]
  change (∑ u, ∑ w, ((stochasticRecord (I := I) K hK hKu).tensor
    (stochasticRecord (I := J) L hL hLw)).map
      (embedding u w * H (u,w) * (embedding u w)ᵀ)) =
    ∑ v, ∑ z, embedding v z * (∑ u, ∑ w, (K v u * L z w) • H (u,w)) * (embedding v z)ᵀ
  simp_rw [stochastic_on_block K L hK hL hKu hLw, Matrix.mul_sum, Matrix.sum_mul]
  let T (uw : U × W) (vz : V × Z) :=
    embedding vz.1 vz.2 * ((K vz.1 uw.1 * L vz.2 uw.2) • H uw) * (embedding vz.1 vz.2)ᵀ
  have hT : (∑ x, ∑ y, T x y) = ∑ y, ∑ x, T x y := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
