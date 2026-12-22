module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick.Limit

/-! The two-probe bound for a completely positive covariance.
The real directions are represented by complex shifts at the labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick

open Filter NormedSpace
open scoped Topology
open scoped ComplexConjugate
variable {I : Type} [DecidableEq I] [Fintype I]

def kernel (C : I → I → ℂ) : Operator I :=
  ∑ i, ∑ j, C i j • (left i * right j)

def base (h : I → ℂ) := pair (product h) (product h)

def wick (C : I → I → ℂ) (h : I → ℂ) := exp (kernel C) (base h)

theorem kernel_add (A B : I → I → ℂ) :
    kernel (fun i j => A i j+B i j) = kernel A + kernel B := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [kernel,add_apply,sum_apply,smul_apply,add_smul,Finset.sum_add_distrib]

theorem kernel_zero : kernel (fun (_ _ : I) => 0) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  simp [kernel,sum_apply,smul_apply]

theorem kernel_rank (v : I → ℂ) :
    kernel (fun i j => conj (v i)*v j) = rank v := by
  rw [rank,first,second,Finset.sum_mul]
  simp only [kernel,Finset.mul_sum,scaled_mul]

theorem kernel_commute (A B : I → I → ℂ) : Commute (kernel A) (kernel B) :=
  Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ =>
    Commute.sum_right _ _ _ fun k _ => Commute.sum_right _ _ _ fun l _ =>
      commute_scaled (((left_left i k).mul_right (left_right i l)).mul_left
        ((left_right k j).symm.mul_right (right_right j l))) _ _

theorem matrix_eq (L : List (I → ℂ)) : matrix L =
    kernel (fun i j => (L.map fun v => conj (v i) * v j).sum) := by
  induction L with
  | nil => simp only [matrix,List.map_nil,List.sum_nil,kernel_zero]
  | cons v L ih =>
    rw [show matrix (v::L) = rank v + matrix L from rfl,ih]
    simp only [List.map_cons,List.sum_cons,kernel_add,kernel_rank]

def Factors (C : I → I → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (A : J → I → ℝ), (∀ j i, 0 ≤ A j i) ∧
    ∀ i k, (∑ j, A j i * A j k) = C i k

def gram (C : I → I → ℝ) (h : I → ℂ) := wick (fun i j => (C i j:ℂ)) h

omit [DecidableEq I] [Fintype I] in
theorem Factors.map {C : I → I → ℝ} (hC : Factors C) {P : Type} (f : P → I) :
    Factors (fun x y => C (f x) (f y)) := by
  obtain ⟨J,j,A,ha,h⟩ := hC
  exact ⟨J,j,fun i x => A i (f x),fun i x => ha i (f x),fun _ _ => h _ _⟩

theorem gram_bound {C : I → I → ℝ} (hC : Factors C)
    (h d e : I → ℂ) {S : Finset I} (hf : 0 < value S (gram C h)) :
    covariance S d e (gram C h) ≤ value S (gram C h) * charge C d e S (gram C h) := by
  classical
  obtain ⟨J,j,A,ha,hg⟩ := hC
  let L := (Finset.univ : Finset J).toList.map fun u i => (A u i : ℂ)
  have he : limit L h = gram C h := by
    have hu : matrix L = kernel (fun i k => (C i k:ℂ)) := by
      rw [matrix_eq]
      congr 1
      funext i k
      rw [← hg,Complex.ofReal_sum]
      unfold L
      rw [List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
      simp only [Function.comp_apply,Complex.conj_ofReal,Complex.ofReal_mul]
    rw [limit,hu]; rfl
  have hb (i k : I) : (L.map fun v => ‖v i‖ * ‖v k‖).sum ≤ C i k := by
    unfold L
    rw [List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
    simpa only [Function.comp_apply,Complex.norm_real,Real.norm_of_nonneg (ha _ _)] using!
      (hg i k).le
  rw [← he] at hf ⊢
  exact bound h d e hb hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick
end
