module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Order
import Mathlib.Tactic

/-! Dissipative mixing on replicas. A quadratic inequality on the image of
the mixing matrix gives injectivity and a uniform bound on the inverse
composed with that matrix, even when the mixer has a kernel. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix

variable {ι : Type*} [Fintype ι] {L J : Matrix ι ι ℝ} {q C : ℝ}

/-- Dissipation on the image of the replica mixer. -/
def Dissipative (L : Matrix ι ι ℝ) (q : ℝ) : Prop :=
  ∀ u, q * ((L *ᵥ u) ⬝ᵥ (L *ᵥ u)) ≤ -((L *ᵥ u) ⬝ᵥ u)

/-- The one-sided Lipschitz inequality for a velocity field. -/
def UpperField (u : (ι → ℝ) → ι → ℝ) (C : ℝ) : Prop :=
  ∀ x y, (x - y) ⬝ᵥ (u x - u y) ≤ C * ((x - y) ⬝ᵥ (x - y))

theorem Upper.field (h : Upper J C) : UpperField J.mulVec C := by
  intro x y
  rw [← Matrix.mulVec_sub]
  exact h _

theorem UpperField.smul {u : (ι → ℝ) → ι → ℝ} (h : UpperField u C)
    {r : ℝ} (hr : 0 ≤ r) : UpperField (fun x => r • u x) (r * C) := by
  intro x y
  rw [← smul_sub, dotProduct_smul, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x y) hr

theorem UpperField.mono {u : (ι → ℝ) → ι → ℝ} (h : UpperField u C)
    {D : ℝ} (hCD : C ≤ D) : UpperField u D :=
  fun x y => (h x y).trans (mul_le_mul_of_nonneg_right hCD (dot_self_nonneg _))

theorem Dissipative.mono (h : Dissipative L q) {q' : ℝ} (hq : q' ≤ q) : Dissipative L q' :=
  fun u => (mul_le_mul_of_nonneg_right hq (dot_self_nonneg _)).trans (h u)

theorem Dissipative.injective (hL : Dissipative L q)
    {u : (ι → ℝ) → ι → ℝ} (hu : UpperField u C) (hC : C < q) :
    Function.Injective (fun x => x + L *ᵥ u x) := by
  intro x y hxy
  have he : L *ᵥ (u x - u y) = -(x - y) := by
    rw [Matrix.mulVec_sub]
    change x + L *ᵥ u x = y + L *ᵥ u y at hxy
    exact sub_eq_iff_eq_add.mpr (by rw [← sub_eq_iff_eq_add'.mpr hxy]; abel)
  have h := hL (u x - u y)
  rw [he, neg_dotProduct, dotProduct_neg, neg_neg, neg_dotProduct, neg_neg] at h
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  apply le_antisymm _ (dot_self_nonneg _)
  by_contra! hp
  exact (mul_lt_mul_of_pos_right hC hp).not_ge (h.trans (hu x y))

private theorem dot_self_le_of_le_neg_dot {x y : ι → ℝ}
    (h : y ⬝ᵥ y ≤ -(y ⬝ᵥ x)) : y ⬝ᵥ y ≤ x ⬝ᵥ x := by
  have hp := dot_self_nonneg (x + y)
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm x y] at hp
  linarith

theorem Dissipative.contract (hL : Dissipative L q) (hq : 1 ≤ q) (x : ι → ℝ) :
    (L *ᵥ x) ⬝ᵥ (L *ᵥ x) ≤ x ⬝ᵥ x := by
  apply dot_self_le_of_le_neg_dot
  simpa using hL.mono hq x

theorem Dissipative.solve (hL : Dissipative L q) (hJ : Upper J C) (hC : C + 1 ≤ q)
    {x y : ι → ℝ} (he : y = L *ᵥ (x - J *ᵥ y)) : y ⬝ᵥ y ≤ x ⬝ᵥ x := by
  have h := hL.mono hC (x - J *ᵥ y)
  rw [← he, dotProduct_sub] at h
  apply dot_self_le_of_le_neg_dot
  linarith [hJ y]

variable [DecidableEq ι]

theorem Dissipative.isUnit_det (hL : Dissipative L q) (hJ : Upper J C) (hC : C < q) :
    IsUnit (1 + L * J).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y h
  rw [Matrix.add_mulVec, Matrix.add_mulVec, one_mulVec, one_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec] at h
  exact hL.injective hJ.field hC h

theorem Dissipative.det_pos (hL : Dissipative L q) (hJ : Upper J C)
    (hC0 : 0 ≤ C) (hC : C < q) : 0 < (1 + L * J).det := by
  by_contra! hn
  let f : ℝ → ℝ := fun t => (1 + L * (t • J)).det
  have hf : Continuous f :=
    (continuous_const.add (continuous_const.mul (continuous_id.smul continuous_const))).matrix_det
  have h0 : 0 ∈ Set.Icc (f 1) (f 0) := by simpa [f] using hn
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn h0
  have hJ' := (hJ.smul ht.1).mono (mul_le_of_le_one_left hC0 ht.2)
  exact (hL.isUnit_det hJ' hC).ne_zero he

theorem Dissipative.inverse_contract (hL : Dissipative L q) (hJ : Upper J C)
    (hC : C + 1 ≤ q) (x : ι → ℝ) :
    let y := ((1 + L * J)⁻¹ * L) *ᵥ x
    y ⬝ᵥ y ≤ x ⬝ᵥ x := by
  let y := ((1 + L * J)⁻¹ * L) *ᵥ x
  have hu := hL.isUnit_det hJ (by linarith)
  have he : (1 + L * J) *ᵥ y = L *ᵥ x := by
    rw [show y = _ from rfl, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ hu]
  rw [Matrix.add_mulVec, one_mulVec, ← mulVec_mulVec] at he
  apply hL.solve hJ hC
  rw [Matrix.mulVec_sub]
  exact eq_sub_of_add_eq he

theorem Dissipative.hsSq_inverse_mul_le (hL : Dissipative L q) (hJ : Upper J C)
    (hC : C + 1 ≤ q) (M : Matrix ι ι ℝ) :
    hsSq ((1 + L * J)⁻¹ * L * M) ≤ hsSq M := by
  simpa using hsSq_mul_le (M := (1 + L * J)⁻¹ * L) (C := 1)
    (fun x => by simpa using hL.inverse_contract hJ hC x) M

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
