module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Transfer.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Cut.Spectral
import UniqueCFT.Entropy.MatrixTraceRestriction
import Mathlib.Tactic.Linarith

/-! # Trace tests of states with two classical records -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I J U V : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V]

private abbrev classicalPart (x : (I × U) × (J × V)) := (x.1.2, x.2.2)
private abbrev quantumPart (x : (I × U) × (J × V)) := (x.1.1, x.2.1)
private abbrev join (t : U × V) (i : I × J) : (I × U) × (J × V) := ((i.1,t.1),(i.2,t.2))

omit [Fintype I] [Fintype J] [Fintype U] [Fintype V] [DecidableEq I] [DecidableEq J] in
/-- Place a quantum matrix on each diagonal block of the two classical records. -/
def block (F : U × V → Matrix (I × J) (I × J) ℝ) :
    Matrix ((I × U) × (J × V)) ((I × U) × (J × V)) ℝ :=
  fun x y => if (x.1.2, x.2.2) = (y.1.2, y.2.2) then
    F (x.1.2, x.2.2) (x.1.1, x.2.1) (y.1.1, y.2.1) else 0

omit [Fintype I] [Fintype J] [Fintype U] [Fintype V] [DecidableEq I] [DecidableEq J] in
theorem block_apply (F : U × V → Matrix (I × J) (I × J) ℝ)
    (i i' : I) (j j' : J) (u u' : U) (v v' : V) :
    block F ((i,u),(j,v)) ((i',u'),(j',v')) =
      if u = u' ∧ v = v' then F (u,v) (i,j) (i',j') else 0 := by
  simp only [block, Prod.mk.injEq]

omit [Fintype I] [Fintype J] [Fintype U] [Fintype V] [DecidableEq I] [DecidableEq J] in
theorem block_sub (F G : U × V → Matrix (I × J) (I × J) ℝ) :
    block F - block G = block (fun t => F t - G t) := by
  ext x y
  by_cases h : classicalPart x = classicalPart y <;> simp only [Matrix.sub_apply, block, h,
    ite_true, ite_false, sub_self]

omit [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V] in
private theorem sum_join {E : Type*} [AddCommMonoid E] (f : (I × U) × (J × V) → E) :
    ∑ x, f x = ∑ t : U × V, ∑ i : I × J, f (join t i) := by
  let e : ((U × V) × (I × J)) ≃ ((I × U) × (J × V)) :=
    (Equiv.prodComm _ _).trans (Equiv.prodProdProdComm I J U V)
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  rfl

private abbrev tested (X : Matrix ((I × U) × (J × V)) ((I × U) × (J × V)) ℝ) (t : U × V)
    : Matrix (I × J) (I × J) ℝ := fun i j => X (join t i) (join t j)

omit [DecidableEq I] [DecidableEq J] in
private theorem trace_block_mul (F : U × V → Matrix (I × J) (I × J) ℝ)
    (X : Matrix ((I × U) × (J × V)) ((I × U) × (J × V)) ℝ) :
    (block F * X).trace = ∑ t, (F t * tested X t).trace := by
  simp only [trace, diag_apply, Matrix.mul_apply]
  rw [sum_join]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
  rw [sum_join]
  change (∑ s : U × V, ∑ j : I × J,
    (if t = s then F t i j else 0) * X (join s j) (join t i)) = _
  rw [Finset.sum_eq_single t]
  · simp only [ite_true, tested]
  · intro s _ hs
    simp only [Ne.symm hs, ite_false, zero_mul, Finset.sum_const_zero]
  · simp

private theorem entry_norm {K : Type*} [Fintype K] [DecidableEq K]
    (X : Matrix K K ℝ) (i j : K) : |X i j| ≤ ‖X‖ := by
  have h := UniqueCFT.Entropy.Mutual.sq_mulVec_le X (Pi.single j 1)
  have he : (∑ k : K, (Pi.single j (1 : ℝ) k) ^ 2) = (1 : ℝ) := by
    simp [Pi.single_apply, ite_pow]
  rw [mulVec_single_one, he, mul_one] at h
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs]
  exact (Finset.single_le_sum (fun k _ => sq_nonneg (X k j)) (Finset.mem_univ i)).trans h

theorem block_close (F G : U × V → Matrix (I × J) (I × J) ℝ) :
    Channel.Close (∑ t, ∑ i, ∑ j, |F t i j - G t i j|) (block F) (block G) := by
  intro X
  rw [block_sub, trace_block_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  simp only [trace, diag_apply, Matrix.mul_apply, Matrix.sub_apply]
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (entry_norm X _ _) (abs_nonneg _)

private theorem trace_le_norm {K : Type*} [Fintype K] [DecidableEq K]
    {A : Matrix K K ℝ} (hA : A.PosSemidef) (X : Matrix K K ℝ) :
    (A * X).trace ≤ ‖X‖ * A.trace := by
  let k := ‖X‖
  have hn : 0 ≤ k := norm_nonneg _
  have hSX : (Xᵀ * X).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  have hi : ‖Xᵀ * X‖ ≤ k^2 := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose_mul_self, sq]
  have h₁ := Cut.positive hA (Cut.below hSX hi)
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul] at h₁
  have hs : (A*Xᵀ).trace = (A*X).trace := by
    rw [← trace_transpose, transpose_mul, transpose_transpose,
      show Aᵀ = A by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq,
      trace_mul_comm]
  have h₂ := Cut.square hA (k • (1 : Matrix K K ℝ) - X)
  simp only [transpose_sub, transpose_smul, transpose_one, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, trace_sub, trace_smul,
    smul_eq_mul, hs] at h₂
  rcases hn.eq_or_lt with hz | hk
  · have hx : X = 0 := norm_eq_zero.mp hz.symm
    simp [hx]
  change (A * X).trace ≤ k * A.trace
  apply le_of_mul_le_mul_left _ hk
  linarith only [h₁, h₂]

private theorem trace_abs_norm {K : Type*} [Fintype K] [DecidableEq K]
    {A : Matrix K K ℝ} (hA : A.PosSemidef) (X : Matrix K K ℝ) :
    |(A * X).trace| ≤ ‖X‖ * A.trace := by
  have h := trace_le_norm hA (-X)
  rw [norm_neg, Matrix.mul_neg, trace_neg] at h
  exact abs_le.mpr ⟨by linarith only [h], trace_le_norm hA X⟩

omit [Fintype U] [Fintype V] in
private theorem block_single_pos (t : U × V) {H : Matrix (I × J) (I × J) ℝ}
    (hH : H.PosSemidef) : (block (fun s => if s = t then H else 0)).PosSemidef := by
  let E : Matrix ((I × U) × (J × V)) (I × J) ℝ :=
    fun x i => if classicalPart x = t then (1 : Matrix (I × J) (I × J) ℝ) (quantumPart x) i else 0
  have he : E * H * Eᵀ = block (fun s => if s = t then H else 0) := by
    ext x y
    simp only [Matrix.mul_apply, transpose_apply, block]
    change (∑ i, (∑ j, E x j * H j i) * E y i) =
      if classicalPart x = classicalPart y then
        (if classicalPart x = t then H else 0) (quantumPart x) (quantumPart y) else 0
    by_cases hx : classicalPart x = t <;> by_cases hy : classicalPart y = t
    · simp [E, hx, hy, Matrix.one_apply, ite_mul, mul_ite]
    · have hd : classicalPart x ≠ classicalPart y := fun h => hy (h ▸ hx)
      simp [E, hy, hd]
    · simp [E, hx]
    · simp [E, hx]
  rw [← he, ← conjTranspose_eq_transpose_of_trivial]
  exact hH.mul_mul_conjTranspose_same E

omit [DecidableEq I] [DecidableEq J] in
private theorem block_single_trace (t : U × V) (H : Matrix (I × J) (I × J) ℝ) :
    (block (fun s => if s = t then H else 0)).trace = H.trace := by
  simp only [trace, diag_apply]
  rw [sum_join]
  simp only [block]
  change (∑ s : U × V, ∑ i : I × J, (if s = t then H else 0) i i) = _
  rw [Finset.sum_eq_single t]
  · simp only [ite_true]
  · intro s _ hs
    simp only [hs, ite_false, Matrix.zero_apply, Finset.sum_const_zero]
  · simp

private theorem test_state (t : U × V) {H : Matrix (I × J) (I × J) ℝ}
    (hH : H.PosSemidef) (hh : H.trace ≤ 1)
    (X : Matrix ((I × U) × (J × V)) ((I × U) × (J × V)) ℝ) :
    |(H * tested X t).trace| ≤ ‖X‖ := by
  have h := trace_abs_norm (block_single_pos t hH) X
  rw [block_single_trace, trace_block_mul] at h
  have he (s : U × V) : ((if s = t then H else 0) * tested X s).trace =
      if s = t then (H * tested X s).trace else 0 := by
    split <;> simp
  simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (mul_one _))

theorem block_weight_close (w v : U × V → ℝ) {H : U × V → Matrix (I × J) (I × J) ℝ}
    (hH : ∀ t, (H t).PosSemidef) (hh : ∀ t, (H t).trace ≤ 1) :
    Channel.Close (∑ t, |w t - v t|) (block fun t => w t • H t) (block fun t => v t • H t) := by
  intro X
  rw [block_sub, trace_block_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [← sub_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (test_state t (hH t) (hh t) X) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw
end
