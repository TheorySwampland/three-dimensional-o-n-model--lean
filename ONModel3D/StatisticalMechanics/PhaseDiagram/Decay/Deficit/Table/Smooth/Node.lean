module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! The extrapolation to zero from the nodes `q`, `4 q`, `9 q`, … has bounded
coefficients, an elementary replacement of the evaluation functional in
positive/branching.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Smooth

open Finset Polynomial


/-- The nodes of the extrapolation. -/
def node (q : ℕ) (i : ℕ) : ℝ := q * ((i:ℝ)+1)^2

/-- The coefficients of the extrapolation to zero. -/
def coefficient (q K i : ℕ) : ℝ := (Lagrange.basis (range K) (node q) i).eval 0

theorem node_injective {q : ℕ} (hq : 0 < q) : Function.Injective (node q) := by
  intro i j h
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have h := mul_left_cancel₀ hq' h
  have := (sq_eq_sq₀ (by positivity : (0:ℝ) ≤ (i:ℝ)+1) (by positivity)).mp h
  exact_mod_cast add_right_cancel this

theorem extrapolate {q : ℕ} (hq : 0 < q) (K : ℕ) (p : ℝ[X]) (hp : p.degree < K) :
    p.eval 0 = ∑ i ∈ range K, coefficient q K i * p.eval (node q i) := by
  have h := Lagrange.eq_interpolate (s := range K) (v := node q) (f := p)
    (node_injective hq).injOn (by simpa using hp)
  conv_lhs => rw [h, Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, coefficient, mul_comm]

/-- The product of the differences of squares. -/
def gap (K i : ℕ) : ℝ := ∏ l ∈ (range K).erase i, |((l:ℝ)+1)^2 - ((i:ℝ)+1)^2|

theorem gap_low (i K : ℕ) (hK : K ≤ i) :
    gap K i * ((i:ℝ)+1) * ((i-K).factorial : ℝ) = ((i+1+K).factorial : ℝ) := by
  induction K with
  | zero => simp [gap, Nat.factorial_succ]
  | succ K ih =>
    have hs : gap (K+1) i = |((K:ℝ)+1)^2 - ((i:ℝ)+1)^2| * gap K i := by
      rw [gap, range_add_one, erase_insert_of_ne (by omega : K ≠ i), prod_insert (by simp), gap]
    have hlt : (K:ℝ)+1 ≤ i := by exact_mod_cast hK
    have hf : ((i-K).factorial : ℝ) = ((i:ℝ)-K) * ((i-(K+1)).factorial : ℝ) := by
      rw [show i-K = (i-(K+1))+1 by omega, Nat.factorial_succ]
      push_cast [Nat.cast_sub hK]; ring
    have hg : ((i+1+(K+1)).factorial : ℝ) = ((i:ℝ)+1+K+1) * ((i+1+K).factorial : ℝ) := by
      rw [show i+1+(K+1) = (i+1+K)+1 by omega, Nat.factorial_succ]; push_cast; ring
    have ih := ih (by omega)
    rw [hf] at ih
    rw [hs, hg, ← ih, abs_of_nonpos (by nlinarith)]
    ring

theorem gap_high (i n : ℕ) :
    2 * ((i:ℝ)+1)^2 * gap (i+1+n) i = (n.factorial : ℝ) * ((i+1+n+(i+1)).factorial : ℝ) := by
  induction n with
  | zero =>
    have h := gap_low i i le_rfl
    have hs : gap (i+1) i = gap i i := by
      rw [gap, range_add_one, erase_insert (by simp), gap, erase_eq_of_notMem (by simp)]
    have hg : ((i+1+0+(i+1)).factorial : ℝ) = (2*((i:ℝ)+1)) * ((i+1+i).factorial : ℝ) := by
      rw [show i+1+0+(i+1) = (i+1+i)+1 by omega, Nat.factorial_succ]; push_cast; ring
    rw [hg, ← h, add_zero, hs]
    simp; ring
  | succ n ih =>
    have hs : gap (i+1+(n+1)) i = |(((i+1+n:ℕ):ℝ)+1)^2 - ((i:ℝ)+1)^2| * gap (i+1+n) i := by
      rw [gap, ← add_assoc, range_add_one, erase_insert_of_ne (by omega), prod_insert (by simp), gap]
    have hg : ((i+1+(n+1)+(i+1)).factorial : ℝ) = ((i:ℝ)+1+n+1+(i+1)) * ((i+1+n+(i+1)).factorial : ℝ) := by
      rw [show i+1+(n+1)+(i+1) = (i+1+n+(i+1))+1 by omega, Nat.factorial_succ]; push_cast; ring
    have hf : ((n+1).factorial : ℝ) = ((n:ℝ)+1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rw [hs, hg, hf, abs_of_nonneg (by push_cast; nlinarith)]
    push_cast
    linear_combination (((i:ℝ)+1+n+1)^2 - ((i:ℝ)+1)^2) * ih

theorem numerator (K i : ℕ) (hi : i < K) :
    ((i:ℝ)+1)^2 * ∏ l ∈ (range K).erase i, ((l:ℝ)+1)^2 = (K.factorial : ℝ)^2 := by
  rw [mul_prod_erase (range K) (fun l => ((l:ℝ)+1)^2) (mem_range.mpr hi), prod_pow,
    ← prod_range_add_one_eq_factorial]
  push_cast; rfl

theorem factorial_sq_le (n i : ℕ) :
    (i+n).factorial ^ 2 ≤ n.factorial * (i+n+i).factorial := by
  have h := Nat.choose_le_centralBinom n (i+n)
  have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*(i+n) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show i+n ≤ 2*(i+n) by omega)
  rw [show 2*(i+n) - n = i+n+i by omega] at h1
  rw [show 2*(i+n) - (i+n) = i+n by omega, ← Nat.centralBinom_eq_two_mul_choose] at h2
  have hpos : 0 < Nat.centralBinom (i+n) := Nat.centralBinom_pos _
  refine Nat.le_of_mul_le_mul_left (c := Nat.centralBinom (i+n)) ?_ hpos
  calc Nat.centralBinom (i+n) * (i+n).factorial^2 = (2*(i+n)).factorial := by rw [← h2]; ring
    _ = (2*(i+n)).choose n * (n.factorial * (i+n+i).factorial) := by rw [← h1]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

/-- The coefficients of the extrapolation are at most two. -/
theorem coefficient_le {q K i : ℕ} (hq : 0 < q) (hi : i < K) : |coefficient q K i| ≤ 2 := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have hprod : |coefficient q K i| = (∏ l ∈ (range K).erase i, ((l:ℝ)+1)^2) / gap K i := by
    rw [coefficient, Lagrange.basis, eval_prod, abs_prod, gap, ← prod_div_distrib]
    refine prod_congr rfl fun l hl => ?_
    have hne : ((l:ℝ)+1)^2 - ((i:ℝ)+1)^2 ≠ 0 := by
      intro h
      refine (mem_erase.mp hl).1 (node_injective hq (?_ : node q l = node q i))
      rw [node, node, sub_eq_zero.mp h]
    have he : (Lagrange.basisDivisor (node q i) (node q l)).eval 0 =
        ((l:ℝ)+1)^2 / (((l:ℝ)+1)^2 - ((i:ℝ)+1)^2) := by
      simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, node]
      rw [← mul_sub, mul_inv, zero_sub, ← neg_sub (((l:ℝ)+1)^2), inv_neg]
      field_simp
    rw [he, abs_div, abs_of_nonneg (by positivity)]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hg := gap_high i n
  have hn := numerator (i+1+n) i (by omega)
  have hf : (((i+1+n).factorial : ℝ))^2 ≤ (n.factorial : ℝ) * ((i+1+n+(i+1)).factorial : ℝ) := by
    exact_mod_cast factorial_sq_le n (i+1)
  have hi2 : (0:ℝ) < ((i:ℝ)+1)^2 := by positivity
  have hpos : 0 < gap (i+1+n) i := by
    have : (0:ℝ) < 2 * ((i:ℝ)+1)^2 * gap (i+1+n) i := by rw [hg]; positivity
    exact pos_of_mul_pos_right this (by positivity)
  rw [hprod, div_le_iff₀ hpos]
  refine le_of_mul_le_mul_left ?_ hi2
  rw [Nat.succ_eq_add_one, hn]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Smooth
end
