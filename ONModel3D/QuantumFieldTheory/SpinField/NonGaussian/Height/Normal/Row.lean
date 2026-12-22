module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal.Axis

/-! Variation of the unnormalized vector when just one matrix row
moves. The preceding form only sees the value coordinates and is
unchanged in this operation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal

open MeasureTheory Wave Metric
open scoped InnerProductSpace

def row (k : Fin 3) (v : Space) : Table := Pi.single k v.ofLp

theorem row_apply (k i j : Fin 3) (v : Space) :
    row k v i j = if i = k then v j else 0 := by
  by_cases hi : i = k <;> simp [row,hi]

theorem continuous_row (k : Fin 3) : Continuous (row k) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [row_apply]
  by_cases hi : i = k
  · simp only [hi,ite_true]
    exact (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous
  · simp only [ite_eq_right hi]
    exact continuous_const

theorem row_bound (k : Fin 3) (v : Space) : ‖row k v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  rw [row_apply]
  split
  · exact PiLp.norm_apply_le v j
  · simp

theorem matrix_row (D : Table) (k : Fin 3) (v w : Space) :
    matrix (D + row k v) w = matrix D w + ⟪v,w⟫_ℝ • axis k := by
  ext i
  simp only [matrix_apply,Pi.add_apply,row_apply,add_mul,Finset.sum_add_distrib,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,axis]
  by_cases hi : i = k
  · subst i
    simp [PiLp.inner_apply,mul_comm]
  · simp [hi]

def tilt (A : Form) (θ : ℝ) (D : Table) : Form :=
  A.comp (ContinuousLinearMap.id ℝ Space + θ • matrix D)

def imageVector (A : Form) (θ : ℝ) (D : Table) : Space :=
  ‖A‖⁻¹ • vector (tilt A θ D)

theorem image_shift (A : Form) (θ : ℝ) (D : Table) (k : Fin 3) (v : Space) :
    imageVector A θ (D + row k v) =
      imageVector A θ D + (θ * A (axis k) / ‖A‖) • v := by
  apply ext_inner_right ℝ
  intro w
  simp only [imageVector,inner_add_left,real_inner_smul_left,vector_apply,tilt,
    ContinuousLinearMap.comp_apply,add_apply,ContinuousLinearMap.id_apply,
    smul_apply,matrix_row,map_add,map_smul,smul_eq_mul]
  ring

theorem tilt_error {D : Table} (hD : D ∈ closedBall (0:Table) 2)
    (A : Form) {θ : ℝ} (ht : 0 ≤ θ) :
    ‖tilt A θ D - A‖ ≤ 12 * θ * ‖A‖ := by
  have h := A.opNorm_comp_le (θ • matrix D)
  rw [tilt,ContinuousLinearMap.comp_add,ContinuousLinearMap.comp_id,
    add_sub_cancel_left]
  rw [norm_smul,Real.norm_of_nonneg ht] at h
  exact h.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_matrix_le (by norm_num : (0:ℝ) ≤ 2)
      (small_entry hD)) ht) (norm_nonneg _)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal
end
