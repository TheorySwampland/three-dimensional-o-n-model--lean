module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Shift
public import Mathlib.LinearAlgebra.Lagrange

/-! Lagrange interpolation on the first half-order nodes. Two interpolation factors are below the cancellation order of the common shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert

open Finset

open Polynomial

variable {d K : ℕ} {b : ℝ} {a : ℤ → ℝ}

def shifts (K : ℕ) := Icc (-(K:ℤ)) K
def base (d : ℕ) := Ico (0:ℤ) d
def polynomial (d : ℕ) (y : ℤ) : ℝ[X] :=
  if y ∈ base d then Lagrange.basis (base d) (fun z => (z:ℝ)) y else 0

def matrix (d : ℕ) (x y : ℤ) := (polynomial d y).eval (x:ℝ)

theorem card_base (d : ℕ) : #(base d) = d := by simp [base, Int.card_Ico]

theorem base_sub (h : d ≤ K) : base d ⊆ shifts K := by
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ico.1 hx
  exact mem_Icc.2 (by omega)

theorem base_inj (d : ℕ) : Set.InjOn (fun z : ℤ => (z:ℝ)) (base d) :=
  fun _ _ _ _ h => Int.cast_injective h

theorem degree (d : ℕ) (y : ℤ) : (polynomial d y).natDegree ≤ d-1 := by
  unfold polynomial
  split
  · rw [Lagrange.natDegree_basis (base_inj d) ‹_›,card_base]
  · simp

theorem reproduce (h : d ≤ K) (x : ℤ) {e : ℕ} (he : e < d) :
    ∑ y ∈ shifts K, matrix d x y * (y:ℝ)^e = (x:ℝ)^e := by
  have hd : ((X:ℝ[X])^e).degree < #(base d) := by
    rw [card_base, degree_X_pow]
    exact_mod_cast he
  have hv := congrArg (eval (x:ℝ)) (Lagrange.eq_interpolate (base_inj d) hd)
  rw [Lagrange.interpolate_apply, eval_finsetSum, eval_pow, eval_X] at hv
  rw [← sum_subset (base_sub h) (f := fun y => matrix d x y * (y:ℝ)^e)
    (fun y _ hy => by simp [matrix,polynomial,hy]), hv]
  refine sum_congr rfl fun y hy => ?_
  rw [matrix, polynomial, ite_eq_left hy, eval_mul, eval_C, eval_pow, eval_X, mul_comm]

theorem shift_eval (h : Shift K b a) (P : ℝ[X]) (hd : P.natDegree < K) :
    ∑ x ∈ shifts K, a x * P.eval (x:ℝ) = 0 := by
  simp only [eval_eq_sum_range, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun e he => ?_
  have he' := mem_range.1 he
  rw [sum_congr rfl (fun x (_ : x ∈ shifts K) =>
    show a x * (P.coeff e * (x:ℝ)^e) = P.coeff e * (a x * (x:ℝ)^e) from mul_left_comm _ _ _),
    ← mul_sum, shifts, h.kill e (by omega), mul_zero]

theorem vanish (h : Shift K b a) (hd : 1 ≤ d) (hK : 2*d ≤ K) (x y : ℤ) :
    ∑ z ∈ shifts K, a z * matrix d z x * matrix d z y = 0 := by
  have hg : (polynomial d x * polynomial d y).natDegree < K :=
    natDegree_mul_le.trans_lt (by have := degree d x; have := degree d y; omega)
  simpa only [matrix, eval_mul, mul_assoc] using shift_eval h _ hg

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert
end
