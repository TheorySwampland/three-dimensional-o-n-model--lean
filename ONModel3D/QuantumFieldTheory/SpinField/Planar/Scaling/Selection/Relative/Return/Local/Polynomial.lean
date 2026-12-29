module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Basic.Real.Basic

/-! Newton interpolation of vector-valued lattice sequences. The
coefficients in the ordinary power basis are explicit linear
combinations of the first values of the sequence. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Polynomial Finset

private def differenceWeight (r j : ℕ) : ℝ :=
  (((-1:ℤ)^(r-j) * (r.choose j:ℤ) : ℤ) : ℝ)

private def interpolation (N j : ℕ) : ℝ[X] :=
  ∑ r ∈ range N, C (differenceWeight r j / r.factorial) * descPochhammer ℝ r

/-- The real weight of the value at `j` in the power coefficient at `k`. -/
def weight (N k j : ℕ) : ℝ := (interpolation N j).coeff k

@[expose] def coefficient {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : ℕ) (f : ℕ → E) (k : ℕ) : E :=
  ∑ j ∈ range N, weight N k j • f j

private theorem interpolation_eval (N j n : ℕ) :
    (interpolation N j).eval (n:ℝ) =
      ∑ r ∈ range N, (n.choose r:ℝ) * differenceWeight r j := by
  change evalRingHom (n:ℝ) (∑ r ∈ range N,
    C (differenceWeight r j / r.factorial) * descPochhammer ℝ r) = _
  rw [map_sum]
  refine sum_congr rfl fun r _ => ?_
  change (C (differenceWeight r j / r.factorial) * descPochhammer ℝ r).eval (n:ℝ) = _
  rw [eval_mul,eval_C,Nat.cast_choose_eq_descPochhammer_div]
  simp only [div_eq_mul_inv]
  ac_rfl

private theorem interpolation_degree {N : ℕ} (hN : 0 < N) (j : ℕ) :
    (interpolation N j).natDegree < N := by
  have hle : (interpolation N j).natDegree ≤ N-1 := by
    apply natDegree_sum_le_of_forall_le
    intro r hr
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree]
    exact Nat.le_pred_of_lt (mem_range.mp hr)
  omega

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem difference_sum {f : ℕ → E} {N r : ℕ} (hr : r < N) :
    (fwdDiff (1:ℕ))^[r] f 0 = ∑ j ∈ range N, differenceWeight r j • f j := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [nsmul_eq_mul,Nat.cast_id,mul_one,zero_add]
  calc
    _ = ∑ j ∈ range (r+1), differenceWeight r j • f j := by
      simp only [differenceWeight,Int.cast_smul_eq_zsmul]
    _ = _ := by
      refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
      have hlt : r < j := Nat.lt_of_succ_le (Nat.not_lt.mp (fun h => hj (mem_range.mpr h)))
      simp [differenceWeight,Nat.choose_eq_zero_of_lt hlt]

private theorem newton_sum {f : ℕ → E} {N : ℕ} (h : (fwdDiff (1:ℕ))^[N] f = 0)
    (n : ℕ) :
    f n = ∑ r ∈ range N, (n.choose r:ℝ) • (fwdDiff (1:ℕ))^[r] f 0 := by
  let g (r : ℕ) := (fwdDiff (1:ℕ))^[r] f 0
  have hz (i : ℕ) : (fwdDiff (1:ℕ))^[i] (0 : ℕ → E) = 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih]
      exact funext fun _ => sub_self _
  have hg (r : ℕ) (hr : N ≤ r) : g r = 0 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hr
    simp only [g,add_comm N i,Function.iterate_add_apply,h,hz,Pi.zero_apply]
  calc
    f n = ∑ r ∈ range (n+1), (n.choose r:ℝ) • g r := by
      simpa only [g,nsmul_eq_mul,Nat.cast_id,mul_one,zero_add,Nat.cast_smul_eq_nsmul] using
        shift_eq_sum_fwdDiff_iter (1:ℕ) f n 0
    _ = ∑ r ∈ range (max (n+1) N), (n.choose r:ℝ) • g r := by
      refine sum_subset (range_mono (le_max_left ..)) fun r _ hr => ?_
      rw [Nat.choose_eq_zero_of_lt (by simpa using hr),Nat.cast_zero,zero_smul]
    _ = _ := by
      symm
      refine sum_subset (range_mono (le_max_right ..)) fun r _ hr => ?_
      change (n.choose r:ℝ) • g r = 0
      rw [hg r (by simpa using hr),smul_zero]

theorem expansion {f : ℕ → E} {N : ℕ} (h : (fwdDiff (1:ℕ))^[N] f = 0)
    (n : ℕ) : f n = ∑ k ∈ range N, (n:ℝ)^k • coefficient N f k := by
  obtain rfl | hN := N.eq_zero_or_pos
  · simpa using congrFun h n
  calc
    f n = ∑ r ∈ range N, (n.choose r:ℝ) • (fwdDiff (1:ℕ))^[r] f 0 := newton_sum h n
    _ = ∑ r ∈ range N, ∑ j ∈ range N,
        ((n.choose r:ℝ) * differenceWeight r j) • f j := by
      refine sum_congr rfl fun r hr => ?_
      rw [difference_sum (mem_range.mp hr),smul_sum]
      exact sum_congr rfl fun j _ => smul_smul _ _ _
    _ = ∑ j ∈ range N, (interpolation N j).eval (n:ℝ) • f j := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [interpolation_eval,sum_smul]
    _ = ∑ j ∈ range N, ∑ k ∈ range N, ((n:ℝ)^k * weight N k j) • f j := by
      refine sum_congr rfl fun j _ => ?_
      rw [eval_eq_sum_range' (interpolation_degree hN j),sum_smul]
      exact sum_congr rfl fun k _ => congrArg (· • f j) (mul_comm _ _)
    _ = _ := by
      rw [sum_comm]
      simp only [coefficient,smul_sum,smul_smul]

theorem unique_expansion (x y : ℕ → E) (N : ℕ)
    (h : ∀ n : ℕ, (∑ k ∈ range N, (n:ℝ)^k • x k) = ∑ k ∈ range N, (n:ℝ)^k • y k)
    (k : ℕ) (hk : k < N) : x k = y k := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro L
  let P (z : ℕ → E) : ℝ[X] := ∑ j ∈ range N, C (L (z j)) * X^j
  have he (z : ℕ → E) (n : ℕ) : (P z).eval (n:ℝ) =
      L (∑ j ∈ range N, (n:ℝ)^j • z j) := by
    change evalRingHom (n:ℝ) (∑ j ∈ range N,C (L (z j)) * X^j) = _
    rw [map_sum,map_sum]
    refine sum_congr rfl fun j _ => ?_
    change (C (L (z j)) * X^j).eval (n:ℝ) = L ((n:ℝ)^j • z j)
    rw [eval_mul,eval_C,eval_pow,eval_X,map_smul,smul_eq_mul,mul_comm]
  have hP : P x = P y := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨n,rfl⟩
    change (P x).eval (n:ℝ) = (P y).eval (n:ℝ)
    rw [he,he,h]
  have hc (z : ℕ → E) : (P z).coeff k = L (z k) := by
    change (lcoeff ℝ k) (∑ j ∈ range N, C (L (z j)) * X^j) = _
    rw [map_sum]
    simp [lcoeff_apply,mem_range.mpr hk]
  rw [map_sub,← hc x,← hc y,hP,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
