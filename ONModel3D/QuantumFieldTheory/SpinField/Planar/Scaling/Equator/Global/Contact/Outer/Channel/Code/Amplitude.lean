module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Transfer.Gram
public import Mathlib.Analysis.Real.Sqrt

/-! Conditional amplitude columns on distinct labels are orthogonal.
Zero-mass columns give zero vectors in the same partial isometry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix
open scoped Kronecker

variable {X Y I J U V Z : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype U] [Fintype V] [Fintype Z] [DecidableEq I] [DecidableEq J]

omit [Fintype I] in
theorem conditional_gram (L : Matrix X I ℝ) (label : X → I)
    (hL : ∀ x i, 0 ≤ L x i) (hs : ∀ x i, label x ≠ i → L x i = 0) :
    (L.map Real.sqrt)ᵀ * L.map Real.sqrt = diagonal (fun i => ∑ x, L x i) := by
  ext i j
  rw [Matrix.mul_apply, diagonal_apply]
  by_cases h : i = j
  · subst j
    simp only [transpose_apply, map_apply, Real.mul_self_sqrt (hL _ _), ite_true]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : label x = i
    · rw [transpose_apply, map_apply, map_apply, hs x j (hx.trans_ne h),
        Real.sqrt_zero, mul_zero]
    · rw [transpose_apply, map_apply, hs x i hx, Real.sqrt_zero, zero_mul]

theorem conditional_amplitude (L : Matrix X I ℝ) (label : X → I)
    (hL : ∀ x i, 0 ≤ L x i) (hs : ∀ x i, label x ≠ i → L x i = 0)
    (hr : ∀ i, (∑ x, L x i) = 0 ∨ (∑ x, L x i) = 1) :
    let W := L.map Real.sqrt
    W * (Wᵀ * W) = W := by
  dsimp only
  rw [conditional_gram L label hL hs]
  ext x i
  rw [mul_diagonal]
  rcases hr i with h | h
  · have hz : L x i = 0 := le_antisymm
      ((Finset.single_le_sum (fun y _ => hL y i) (Finset.mem_univ x)).trans_eq h) (hL x i)
    simp [h, hz]
  · rw [h, mul_one]

def reconstructedDensity (ix : X × U → I) (iy : Y × V → J)
    (L : U → Matrix X I ℝ) (R : V → Matrix Y J ℝ)
    (S : Matrix ((I × U) × (J × V)) Z ℝ) :
    Matrix ((X × U) × (Y × V)) Z ℝ :=
  .of fun xy z =>
    L xy.1.2 xy.1.1 (ix xy.1) * R xy.2.2 xy.2.1 (iy xy.2) *
      S ((ix xy.1,xy.1.2),(iy xy.2,xy.2.2)) z

def labelAmplitude (S : Matrix ((I × U) × (J × V)) Z ℝ) (u : U) (v : V) :
    Matrix (I × J) Z ℝ :=
  .of fun ij z => Real.sqrt (S ((ij.1,u),(ij.2,v)) z)

omit [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype Z] [DecidableEq I] [DecidableEq J] in
theorem reconstructed_slice (ix : X × U → I) (iy : Y × V → J)
    (L : U → Matrix X I ℝ) (R : V → Matrix Y J ℝ)
    (S : Matrix ((I × U) × (J × V)) Z ℝ)
    (hL : ∀ u x i, 0 ≤ L u x i) (hR : ∀ v y j, 0 ≤ R v y j)
    (hl : ∀ u x i, ix (x,u) ≠ i → L u x i = 0)
    (hr : ∀ v y j, iy (y,v) ≠ j → R v y j = 0) (u : U) (v : V) :
    ((reconstructedDensity ix iy L R S).map Real.sqrt).submatrix
        (fun xy => ((xy.1,u),(xy.2,v))) id =
      ((L u).map Real.sqrt ⊗ₖ (R v).map Real.sqrt) * labelAmplitude S u v := by
  ext ⟨x,y⟩ z
  simp only [submatrix_apply, id_eq, map_apply, reconstructedDensity, of_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, labelAmplitude,
    Real.sqrt_mul (mul_nonneg (hL _ _ _) (hR _ _ _)), Real.sqrt_mul (hL _ _ _)]
  rw [Finset.sum_eq_single (ix (x,u))]
  · rw [Finset.sum_eq_single (iy (y,v))]
    · intro j _ hj
      rw [hr _ _ _ (Ne.symm hj), Real.sqrt_zero, mul_zero, zero_mul]
    · simp
  · intro i _ hi
    simp [hl _ _ _ (Ne.symm hi)]
  · simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
