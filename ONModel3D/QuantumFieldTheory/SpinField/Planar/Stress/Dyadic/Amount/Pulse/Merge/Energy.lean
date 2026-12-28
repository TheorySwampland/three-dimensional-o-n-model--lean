module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Merge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Merge.Pair

/-!
# Orthogonal stacking and the energy of the private noise
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Merge


open Matrix
variable {P I K L W A B : Type}

def stack (e : P ≃ (K ⊕ L)) (M : Matrix K W ℝ) (N : Matrix L W ℝ) : Matrix P W ℝ :=
  fun p j => fromRows M N (e p) j

theorem stack_gram [Fintype W] [DecidableEq P] [DecidableEq K] [DecidableEq L]
    (e : P ≃ (K ⊕ L)) {M : Matrix K W ℝ} {N : Matrix L W ℝ}
    (hM : M * Mᵀ = 1) (hN : N * Nᵀ = 1) (h : M * Nᵀ = 0) :
    stack e M N * (stack e M N)ᵀ = 1 := by
  have h' : N * Mᵀ = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using
      congrArg Matrix.transpose h
  have he : fromRows M N * (fromRows M N)ᵀ = 1 := by
    rw [transpose_fromRows, fromRows_mul_fromCols, hM,hN,h,h',fromBlocks_one]
  ext i j
  change (fromRows M N * (fromRows M N)ᵀ) (e i) (e j) = _
  simp only [he,Matrix.one_apply,e.injective.eq_iff]

theorem stack_signal [Fintype P] [Fintype K] [Fintype L] (e : P ≃ (K ⊕ L))
    (M : Matrix K W ℝ) (N : Matrix L W ℝ) (v : K → ℝ) (w : L → ℝ) :
    (stack e M N)ᵀ *ᵥ ((Sum.elim v w) ∘ e) = Mᵀ *ᵥ v + Nᵀ *ᵥ w := by
  rw [← fromCols_mulVec_sumElim, ← transpose_fromRows]
  funext i
  exact Equiv.sum_comp e (fun k => fromRows M N k i * Sum.elim v w k)

variable [Fintype I] [Fintype K] [Fintype L] [Fintype A] [Fintype B]

private theorem zero_row {X : Type} (M : Matrix K X ℝ) {i : X}
    (hz : ∀ k, M k i = 0) (v : K → ℝ) : (Mᵀ *ᵥ v) i = 0 := by
  simp only [mulVec,dotProduct,transpose_apply,hz,zero_mul,Finset.sum_const_zero]

private theorem remaining_sum [DecidableEq K] (M : Matrix K (I ⊕ (A ⊕ B)) ℝ)
    (U : Matrix K I ℝ) (hM : M * Mᵀ = 1) (hu : ∀ k i, M k (.inl i) = U k i)
    (v : K → ℝ) :
    (∑ a, ((Mᵀ *ᵥ v) (.inr (.inl a)))^2) +
      (∑ b, ((Mᵀ *ᵥ v) (.inr (.inr b)))^2) =
      (∑ k, v k ^ 2) - ∑ i, ((Uᵀ *ᵥ v) i)^2 := by
  have he (i : I) : (Mᵀ *ᵥ v) (.inl i) = (Uᵀ *ᵥ v) i := by
    simp only [mulVec, dotProduct, transpose_apply, hu]
  have hh := White.project_dot hM v v
  simp only [dotProduct, ← sq, Fintype.sum_sum_type, he] at hh
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hh)

theorem loss [DecidableEq K] (M : Matrix K (I ⊕ (A ⊕ B)) ℝ)
    (N : Matrix L (I ⊕ (A ⊕ B)) ℝ) (U : Matrix K I ℝ)
    (hM : M * Mᵀ = 1) (hu : ∀ k i, M k (.inl i) = U k i)
    (hMB : ∀ k b, M k (.inr (.inr b)) = 0)
    (hNA : ∀ l a, N l (.inr (.inl a)) = 0) (v : K → ℝ) (w : L → ℝ) :
    (∑ a, ((Mᵀ *ᵥ v + Nᵀ *ᵥ w) (.inr (.inl a)))^2) =
      (∑ k, v k ^ 2) - ∑ i, ((Uᵀ *ᵥ v) i)^2 := by
  have hm (b : B) := zero_row M (fun k => hMB k b) v
  have hn (a : A) := zero_row N (fun l => hNA l a) w
  rw [← remaining_sum M U hM hu v]
  simp [hm,hn]

theorem loss_right [DecidableEq L] (M : Matrix K (I ⊕ (A ⊕ B)) ℝ)
    (N : Matrix L (I ⊕ (A ⊕ B)) ℝ) (V : Matrix L I ℝ)
    (hN : N * Nᵀ = 1) (hv : ∀ l i, N l (.inl i) = V l i)
    (hMB : ∀ k b, M k (.inr (.inr b)) = 0)
    (hNA : ∀ l a, N l (.inr (.inl a)) = 0) (v : K → ℝ) (w : L → ℝ) :
    (∑ b, ((Mᵀ *ᵥ v + Nᵀ *ᵥ w) (.inr (.inr b)))^2) =
      (∑ l, w l ^ 2) - ∑ i, ((Vᵀ *ᵥ w) i)^2 := by
  have hm (b : B) := zero_row M (fun k => hMB k b) v
  have hn (a : A) := zero_row N (fun l => hNA l a) w
  rw [← remaining_sum N V hN hv w]
  simp [hm,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Merge
end
