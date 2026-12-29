module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Sum.Block

/-! Fidelity of two sums is bounded by the sum of pairwise
fidelities. The trace test restricts to a contraction in each block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]

set_option maxHeartbeats 500000 in
private theorem rectangular_polar_back (A U : Matrix J I ℝ) (hU : ‖U‖ ≤ 1)
    (hA : U * CFC.sqrt (Aᵀ*A) = A) : Uᵀ*A = CFC.sqrt (Aᵀ*A) := by
  let S := CFC.sqrt (Aᵀ*A)
  let f : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I := realOp S
  let g : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J := realOp A
  let T : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J := realOp U
  have hT : ‖T‖ ≤ 1 := hU
  have hgram : f.adjoint.comp f = g.adjoint.comp g := by
    have h : Sᵀ*S = Aᵀ*A := by
      rw [sqrt_symmetric]
      apply CFC.sqrt_mul_sqrt_self
      rw [← conjTranspose_eq_transpose_of_trivial A]
      exact (posSemidef_conjTranspose_mul_self A).nonneg
    rw [← conjTranspose_eq_transpose_of_trivial S,← conjTranspose_eq_transpose_of_trivial A] at h
    have he := congrArg (fun M : Matrix I I ℝ => realOp M) h
    simpa only [realOp_mul,realOp_adjoint] using he
  have hf (x : EuclideanSpace ℝ I) : T (f x) = g x := by
    have h := congrArg (fun M : Matrix J I ℝ => realOp M) hA
    rw [realOp_mul] at h
    exact DFunLike.congr_fun h x
  have hb (x : EuclideanSpace ℝ I) : T.adjoint (g x) = f x := by
    have hn : ‖g x‖ = ‖f x‖ := by
      rw [ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_left,
        ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_left,hgram]
    apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ)
    · have hT' : ‖T.adjoint‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
      exact (T.adjoint.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hT').trans_eq hn)
    · rw [ContinuousLinearMap.adjoint_inner_left,hf,inner_self_eq_norm_sq,hn]
  apply realOp.injective
  rw [realOp_mul,← conjTranspose_eq_transpose_of_trivial U,realOp_adjoint]
  exact ContinuousLinearMap.ext hb

private theorem sqrt_sum_split (P : J → Matrix I I ℝ) (hp : ∀ j, 0 ≤ P j) :
    ∃ U : J → Matrix I I ℝ, (∀ j, ‖U j‖ ≤ 1) ∧
      CFC.sqrt (∑ j, P j) = ∑ j, (U j)ᵀ * CFC.sqrt (P j) := by
  let A := stack (fun j => CFC.sqrt (P j))
  have hA : Aᵀ*A = ∑ j, P j := by
    change (stack (fun j => CFC.sqrt (P j)))ᵀ * stack (fun j => CFC.sqrt (P j)) = _
    rw [stack_gram]
    exact sum_congr rfl fun j _ => by rw [sqrt_symmetric,CFC.sqrt_mul_sqrt_self _ (hp j)]
  obtain ⟨U,hU,hUA⟩ := rectangular_polar A
  have hb := rectangular_polar_back A U hU hUA
  refine ⟨rowBlock U,rowBlock_contraction hU,?_⟩
  calc
    _ = Uᵀ*A := by rw [hb,hA]
    _ = (stack (rowBlock U))ᵀ * stack (fun j => CFC.sqrt (P j)) := by rw [stack_rowBlock]
    _ = _ := stack_gram _ _

theorem fidelity_sum_le (P : J → Matrix I I ℝ) (Q : K → Matrix I I ℝ)
    (hp : ∀ j, 0 ≤ P j) (hq : ∀ k, 0 ≤ Q k) :
    fidelity (∑ j, P j) (∑ k, Q k) ≤ ∑ j, ∑ k, fidelity (P j) (Q k) := by
  obtain ⟨U,hU,hP⟩ := sqrt_sum_split P hp
  obtain ⟨V,hV,hQ⟩ := sqrt_sum_split Q hq
  let S (j : J) := CFC.sqrt (P j)
  let T (k : K) := CFC.sqrt (Q k)
  have hQ' : CFC.sqrt (∑ k, Q k) = ∑ k, T k * V k := by
    have he := congrArg Matrix.transpose hQ
    simpa only [transpose_sum,transpose_mul,transpose_transpose,sqrt_symmetric] using he
  unfold fidelity
  rw [hP,hQ']
  obtain ⟨W,hW,he⟩ := trace_attain ((∑ j, (U j)ᵀ * S j) * ∑ k, T k * V k)
  have hsum : ((∑ j, (U j)ᵀ * S j) * (∑ k, T k * V k)) * W =
      ∑ j, ∑ k, ((U j)ᵀ * S j) * (T k * V k) * W := by
    rw [Matrix.sum_mul,Matrix.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_sum,Matrix.sum_mul]
  rw [← he,hsum,trace_sum]
  simp_rw [trace_sum]
  refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  have hu : ‖(U j)ᵀ‖ ≤ 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial (U j),l2_opNorm_conjTranspose]
    exact hU j
  let Z := V k * W * (U j)ᵀ
  have hz : ‖Z‖ ≤ 1 := by
    have hvw : ‖V k * W‖ ≤ 1 :=
      (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg W) (hV k)).trans hW)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hvw).trans hu)
  have ht : (((U j)ᵀ*S j)*(T k*V k)*W).trace = ((S j*T k)*Z).trace := calc
    _ = ((U j)ᵀ * ((S j*T k)*(V k*W))).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [trace_mul_comm (U j)ᵀ,Matrix.mul_assoc]
  rw [ht]
  exact (le_abs_self _).trans (trace_test (S j*T k) Z hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
