module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-! Exact finite integration on the scalar homotopy of the
posterior. At total degree n only the moments through n enter.
The target may be an arbitrary real vector space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center.Quadrature

open Finset Matrix

def node (n : ℕ) (i : Fin (n+1)) := (i.val : ℝ) / (n+1:ℝ)

theorem node_mem (n : ℕ) (i : Fin (n+1)) : node n i ∈ Set.Ico (0:ℝ) 1 := by
  unfold node
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
  exact_mod_cast i.isLt

theorem weights (n : ℕ) :
    ∃ w : Fin (n+1) → ℝ, ∀ k ≤ n, ∑ i, w i * node n i ^ k = (k+1:ℝ)⁻¹ := by
  have hi : Function.Injective (node n) := by
    intro i j h
    unfold node at h
    apply Fin.ext
    exact Nat.cast_injective (div_left_inj₀ (by positivity : (n+1:ℝ) ≠ 0) |>.mp h)
  have hu : IsUnit (vandermonde (node n)) := by
    rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,det_vandermonde_ne_zero_iff]
    exact hi
  obtain ⟨w,hw⟩ := vecMul_surjective_iff_isUnit.mpr hu fun i => ((i.val:ℝ)+1)⁻¹
  exact ⟨w,fun k hk => congrFun hw ⟨k,Nat.lt_succ_of_le hk⟩⟩

def weight (n : ℕ) := (weights n).choose

theorem moment (n k : ℕ) (hk : k ≤ n) :
    ∑ i, weight n i * node n i ^ k = (k+1:ℝ)⁻¹ :=
  (weights n).choose_spec k hk

theorem total (n : ℕ) : ∑ i, weight n i = 1 := by
  simpa using moment n 0 (Nat.zero_le _)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def integrate (n : ℕ) (f : ℝ → E) : E := ∑ i, weight n i • f (node n i)

theorem constant (n : ℕ) (x : E) : integrate n (fun _ => x) = x := by
  rw [integrate,← Finset.sum_smul,total,one_smul]

theorem polynomial (n : ℕ) (f : ℝ → E) (p : ℕ → E)
    (h : ∀ t ∈ Set.Ico (0:ℝ) 1, f t = ∑ k ∈ range (n+1), t^k • p k) :
    integrate n f = ∑ k ∈ range (n+1), (k+1:ℝ)⁻¹ • p k := by
  unfold integrate
  simp_rw [fun i => h _ (node_mem n i),Finset.smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_smul,moment n k (mem_range_succ_iff.mp hk)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center.Quadrature
end
