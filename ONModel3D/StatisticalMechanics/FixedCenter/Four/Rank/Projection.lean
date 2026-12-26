module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Energy

/-! A threshold decomposition of a positive matrix. The upper
part contains only the eigenvalues strictly above the threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Matrix Finset
open PhaseDiagram.Decay.Deficit.Schatten (eigenvector eigenvector_dot mulVec_eigenvector
  func func_congr func_mul func_mulVec func_transpose func_posSemidef func_add func_id
  func_one dot_func bessel_eigenvector posSemidef_transpose sum_eigenvector)

variable {T : Type} [Fintype T] [DecidableEq T] {K D : Matrix T T ℝ} {L e : ℝ}

variable (hK : K.PosSemidef) (S : ℝ)

def kept := func hK.isHermitian fun t => if S < t then (0 : ℝ) else 1

def removed := func hK.isHermitian fun t => if S < t then (1 : ℝ) else 0

def lower := func hK.isHermitian fun t => if S < t then 0 else t

def upper := func hK.isHermitian fun t => if S < t then t else 0

def root := func hK.isHermitian Real.sqrt

def indices := Finset.univ.filter fun i => S < hK.isHermitian.eigenvalues i

theorem root_symm : (root hK)ᵀ = root hK := func_transpose _

theorem root_sq : root hK * root hK = K := by
  rw [root, func_mul]
  exact (func_congr _ (fun i => Real.mul_self_sqrt (hK.eigenvalues_nonneg i))).trans (func_id _)

theorem root_gram : (root hK)ᵀ * root hK = K := by rw [root_symm, root_sq]

theorem root_energy (x : T → ℝ) : energy (root hK *ᵥ x) = x ⬝ᵥ K *ᵥ x := by
  rw [energy_mulVec, root_gram]

theorem root_col (i : T) : energy ((root hK).col i) = K i i := by
  rw [energy_col, root_gram]

theorem kept_symm : (kept hK S)ᵀ = kept hK S := func_transpose _

theorem removed_symm : (removed hK S)ᵀ = removed hK S := func_transpose _

theorem kept_add_removed : kept hK S + removed hK S = 1 := by
  rw [kept, removed, func_add]
  refine (func_congr _ ?_).trans (func_one _)
  intro i
  split_ifs <;> simp

theorem kept_sq : kept hK S * kept hK S = kept hK S := by
  rw [kept, func_mul]
  refine func_congr _ fun i => ?_
  split_ifs <;> simp

theorem removed_sq : removed hK S * removed hK S = removed hK S := by
  rw [removed, func_mul]
  refine func_congr _ fun i => ?_
  split_ifs <;> simp

theorem lower_add_upper : lower hK S + upper hK S = K := by
  rw [lower, upper, func_add]
  refine (func_congr _ ?_).trans (func_id _)
  intro i
  split_ifs <;> simp

theorem lower_psd : (lower hK S).PosSemidef := by
  refine func_posSemidef _ fun i => ?_
  split_ifs
  · exact le_rfl
  · exact hK.eigenvalues_nonneg i

theorem upper_psd : (upper hK S).PosSemidef := by
  refine func_posSemidef _ fun i => ?_
  split_ifs
  · exact hK.eigenvalues_nonneg i
  · exact le_rfl

theorem upper_diag_le (i : T) : upper hK S i i ≤ K i i := by
  have h := congrArg (fun A : Matrix T T ℝ => A i i) (lower_add_upper hK S)
  exact (le_add_of_nonneg_left (lower_psd hK S).diag_nonneg).trans_eq h

theorem kept_compress : kept hK S * K * kept hK S = lower hK S := by
  conv_lhs => lhs; rhs; rw [← func_id hK.isHermitian]
  rw [kept, lower, func_mul, func_mul]
  refine func_congr _ fun i => ?_
  split_ifs <;> simp

theorem removed_compress : removed hK S * K * removed hK S = upper hK S := by
  conv_lhs => lhs; rhs; rw [← func_id hK.isHermitian]
  rw [removed, upper, func_mul, func_mul]
  refine func_congr _ fun i => ?_
  split_ifs <;> simp

theorem upper_root : (removed hK S * root hK)ᵀ * (removed hK S * root hK) = upper hK S := by
  rw [transpose_mul, root_symm, removed_symm, Matrix.mul_assoc, ← Matrix.mul_assoc (removed hK S),
    removed_sq, ← Matrix.mul_assoc, root, removed, func_mul, func_mul, upper]
  refine func_congr _ fun i => ?_
  split_ifs
  · simp only [mul_one, Real.mul_self_sqrt (hK.eigenvalues_nonneg i)]
  · simp

theorem trace_func (f : ℝ → ℝ) :
    (func hK.isHermitian f).trace = ∑ i, f (hK.isHermitian.eigenvalues i) := by
  simp only [func, Matrix.trace_sum, trace_smul, trace_vecMulVec, eigenvector_dot, ite_true,
    smul_eq_mul, mul_one]

theorem trace_eigenvalues : K.trace = ∑ i, hK.isHermitian.eigenvalues i :=
  (congrArg Matrix.trace (func_id hK.isHermitian)).symm.trans (trace_func hK _)

theorem trace_upper : (upper hK S).trace = ∑ i ∈ indices hK S, hK.isHermitian.eigenvalues i := by
  rw [upper, trace_func hK, indices, Finset.sum_filter]

theorem mass_lower : mass (lower hK S) =
    ∑ i, if S < hK.isHermitian.eigenvalues i then 0 else (hK.isHermitian.eigenvalues i)^2 := by
  rw [mass_eq, posSemidef_transpose (lower_psd hK S), lower, func_mul, trace_func hK]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [sq]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
