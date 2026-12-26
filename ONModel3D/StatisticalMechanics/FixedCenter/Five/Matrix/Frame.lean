module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Dissipation
import Mathlib.Tactic

/-! The negative projection and rank-two skew term in the replica mixer. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix

variable {κ : Type*} [Fintype κ] {P : Matrix κ κ ℝ} {e k : κ → ℝ} {a ε : ℝ}

/-- Two orthogonal unit vectors in the image of an orthogonal projection. -/
structure Frame (P : Matrix κ κ ℝ) (e k : κ → ℝ) : Prop where
  symm : P.IsSymm
  idem : P * P = P
  fix_e : P *ᵥ e = e
  fix_k : P *ᵥ k = k
  unit_e : e ⬝ᵥ e = 1
  unit_k : k ⬝ᵥ k = 1
  orthogonal : e ⬝ᵥ k = 0

/-- The replica mixer, with a symmetric part supported on the range of `P`. -/
def skew (P : Matrix κ κ ℝ) (e k : κ → ℝ) (a ε : ℝ) : Matrix κ κ ℝ :=
  a • (-P + ε • (vecMulVec e k - vecMulVec k e))

/-- The skew part without its scalar coefficient. -/
def turn (e k x : κ → ℝ) : κ → ℝ := (k ⬝ᵥ x) • e - (e ⬝ᵥ x) • k

theorem outer_mulVec (e k x : κ → ℝ) : vecMulVec e k *ᵥ x = (k ⬝ᵥ x) • e := by
  ext i
  rw [Matrix.vecMulVec_mulVec]
  change e i * (k ⬝ᵥ x) = (k ⬝ᵥ x) * e i
  exact mul_comm _ _

theorem skew_mulVec (P : Matrix κ κ ℝ) (e k : κ → ℝ) (a ε : ℝ) (x : κ → ℝ) :
    skew P e k a ε *ᵥ x = a • (-(P *ᵥ x) + ε • turn e k x) := by
  rw [skew, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    Matrix.sub_mulVec, outer_mulVec, outer_mulVec, turn]

theorem skew_mulVec_signed (P : Matrix κ κ ℝ) (e k : κ → ℝ) (a : ℝ)
    (hε : ε ^ 2 = 1) (x : κ → ℝ) :
    skew P e k a ε *ᵥ (ε • x) = a • (turn e k x - ε • (P *ᵥ x)) := by
  rw [Matrix.mulVec_smul, skew_mulVec, smul_comm ε a, smul_add, smul_neg, smul_smul,
    ← sq, hε, one_smul, neg_add_eq_sub]

theorem turn_dot_self (e k x : κ → ℝ) : turn e k x ⬝ᵥ x = 0 := by
  simp only [turn, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

namespace Frame

variable (h : Frame P e k)

include h

theorem projection_dot (x y : κ → ℝ) : (P *ᵥ x) ⬝ᵥ y = x ⬝ᵥ P *ᵥ y := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, h.symm.eq]

theorem projection_sq (x : κ → ℝ) : (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = (P *ᵥ x) ⬝ᵥ x := by
  rw [h.projection_dot, Matrix.mulVec_mulVec, h.idem, dotProduct_comm]

theorem projection_dot_turn (x : κ → ℝ) : (P *ᵥ x) ⬝ᵥ turn e k x = 0 := by
  rw [h.projection_dot, turn, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    h.fix_e, h.fix_k, dotProduct_comm]
  exact turn_dot_self _ _ _

theorem turn_sq (x : κ → ℝ) : turn e k x ⬝ᵥ turn e k x = (k ⬝ᵥ x) ^ 2 + (e ⬝ᵥ x) ^ 2 := by
  have hke : k ⬝ᵥ e = 0 := by rw [dotProduct_comm, h.orthogonal]
  simp only [turn, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, h.unit_e, h.unit_k, h.orthogonal, hke]
  ring

theorem turn_sq_le (x : κ → ℝ) : turn e k x ⬝ᵥ turn e k x ≤ (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
  have hke : k ⬝ᵥ e = 0 := by rw [dotProduct_comm, h.orthogonal]
  have he : e ⬝ᵥ P *ᵥ x = e ⬝ᵥ x := by rw [← h.projection_dot, h.fix_e]
  have hk : k ⬝ᵥ P *ᵥ x = k ⬝ᵥ x := by rw [← h.projection_dot, h.fix_k]
  have hp := dot_self_nonneg (P *ᵥ x - (e ⬝ᵥ x) • e - (k ⬝ᵥ x) • k)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (P *ᵥ x) e, dotProduct_comm (P *ᵥ x) k, he, hk, h.unit_e, h.unit_k,
    h.orthogonal, hke] at hp
  rw [h.turn_sq]
  linarith

theorem mixed_sq_le (hε : ε ^ 2 = 1) (x : κ → ℝ) :
    let y := -(P *ᵥ x) + ε • turn e k x
    y ⬝ᵥ y ≤ 2 * ((P *ᵥ x) ⬝ᵥ x) := by
  have hzero : turn e k x ⬝ᵥ (P *ᵥ x) = 0 := by rw [dotProduct_comm, h.projection_dot_turn]
  simp only [add_dotProduct, dotProduct_add, neg_dotProduct, dotProduct_neg,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hzero, h.projection_dot_turn]
  linarith [h.projection_sq x, h.turn_sq_le x,
    congrArg (fun t => t * (turn e k x ⬝ᵥ turn e k x)) hε]

/-- This is the inverse quadratic estimate on the image, with no inverse on the kernel. -/
theorem dissipative (ha : 0 < a) (hε : ε ^ 2 = 1) :
    Dissipative (skew P e k a ε) (1 / (2 * a)) := by
  intro x
  rw [skew_mulVec, smul_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, add_dotProduct _ _ x, neg_dotProduct, smul_dotProduct, turn_dot_self,
    smul_zero, add_zero, mul_neg, neg_neg]
  field_simp
  exact h.mixed_sq_le hε x

end Frame

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
