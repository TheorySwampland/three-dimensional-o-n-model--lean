module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal.Diagonal
public import Mathlib.Analysis.Complex.Basic

/-! Recover one bidegree by interpolation in the constant c. The
substitution exponent is chosen larger than the t-degree under test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal

open PowerSeries

variable {N d j k : ℕ} {p q : Plane}

def slice (N d : ℕ) (p : Plane) : Polynomial ℂ :=
  ∑ l ∈ Finset.range (d+1), Polynomial.C
    (if (N+1)*l ≤ d then coeff (d-(N+1)*l) (coeff l p) else 0) * Polynomial.X^l

theorem eval_slice (N d : ℕ) (p : Plane) (c : ℂ) :
    (slice N d p).eval c = coeff d (diagonal N c p) := by
  simp only [slice,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,coeff_diagonal]

theorem coeff_slice (N j k : ℕ) (p : Plane) :
    (slice N ((N+1)*j+k) p).coeff j = coeff k (coeff j p) := by
  have hj : j ∈ Finset.range ((N+1)*j+k+1) := by
    have : j ≤ (N+1)*j := Nat.le_mul_of_pos_left j (Nat.succ_pos N)
    rw [Finset.mem_range]
    omega
  rw [slice,Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem j hj]
  · rw [Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,ite_eq_left (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  exact fun l _ hl => by rw [Polynomial.coeff_C_mul_X_pow,ite_eq_right hl.symm]

theorem extract (h : ∀ c, coeff ((N+1)*j+k) (diagonal N c p) =
    coeff ((N+1)*j+k) (diagonal N c q)) :
    coeff k (coeff j p) = coeff k (coeff j q) := by
  have he : slice N ((N+1)*j+k) p = slice N ((N+1)*j+k) q :=
    Polynomial.funext fun c => by rw [eval_slice,eval_slice,h]
  rw [← coeff_slice N j k p,← coeff_slice N j k q,he]

theorem zero_before (hp : ∀ l < j, coeff l p = 0)
    (hk : ∀ m < k, coeff m (coeff j p) = 0) (hN : k ≤ N)
    (hd : d < (N+1)*j+k) (c : ℂ) : coeff d (diagonal N c p) = 0 := by
  rw [coeff_diagonal]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : (N+1)*l ≤ d
  · rw [ite_eq_left hl]
    have hlj : l ≤ j := by
      by_contra hn
      have hm := Nat.mul_le_mul_left (N+1) (Nat.succ_le_of_lt (not_le.mp hn))
      rw [Nat.mul_succ] at hm
      omega
    rcases hlj.lt_or_eq with hh|rfl
    · rw [hp _ hh,map_zero,zero_mul]
    rw [hk _ (by omega),zero_mul]
  rw [ite_eq_right hl,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal
end
