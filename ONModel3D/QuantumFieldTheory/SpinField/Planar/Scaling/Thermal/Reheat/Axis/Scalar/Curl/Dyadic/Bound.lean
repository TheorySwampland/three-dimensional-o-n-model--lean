module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/-! Summable dyadic increments yield a uniform norm bound when all
later states have controlled pairings with the increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Dyadic

open scoped InnerProductSpace

theorem bounded {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : E →L[ℝ] E} {w u : ℕ → E} {b : ℕ → ℝ} {C : ℝ}
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (hs : ∀ x y, ⟪A x,y⟫_ℝ = ⟪x,A y⟫_ℝ)
    (h0 : w 0 = u 0) (hstep : ∀ n, w (n+1) = (8:ℝ) • A (w n) + u (n+1))
    (hu : ∀ n, ‖u n‖ ≤ b n) (hbs : Summable (fun n => (8:ℝ)^n * b n))
    (ht : ∀ m k, k ≤ m → |⟪w m,u k⟫_ℝ| ≤ C * b k) :
    ∃ D : ℝ, ∀ n, ‖w n‖ ≤ D := by
  let L : E →L[ℝ] E := (8:ℝ) • A
  have hrec (n : ℕ) : w (n+1) = L (w n) + u (n+1) := hstep n
  have hnorm (d : ℕ) (x : E) : ‖((L : E → E)^[d]) x‖ ≤ (8:ℝ)^d * ‖x‖ := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      change ‖(8:ℝ) • A (((L : E → E)^[d]) x)‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 8), mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hA _).trans ih) (by norm_num)
  have hinner (x y : E) : ⟪x,L y⟫_ℝ = ⟪L x,y⟫_ℝ := by
    change ⟪x,(8:ℝ) • A y⟫_ℝ = ⟪(8:ℝ) • A x,y⟫_ℝ
    rw [real_inner_smul_right, real_inner_smul_left, hs]
  have hmove (d : ℕ) (x y : E) :
      ⟪x,((L : E → E)^[d]) y⟫_ℝ = ⟪((L : E → E)^[d]) x,y⟫_ℝ := by
    induction d generalizing x y with
    | zero => rfl
    | succ d ih =>
      calc
        _ = ⟪L x,((L : E → E)^[d]) y⟫_ℝ := by rw [Function.iterate_succ_apply', hinner]
        _ = ⟪((L : E → E)^[d]) (L x),y⟫_ℝ := ih _ _
        _ = _ := by rw [Function.iterate_succ_apply]
  have hexpand (n d : ℕ) : w (n+d) =
      ((L : E → E)^[d]) (w n) +
        ∑ k ∈ Finset.range d, ((L : E → E)^[d-(k+1)]) (u (n+(k+1))) := by
    induction d with
    | zero => simp
    | succ d ih =>
      calc
        _ = L (w (n+d)) + u (n+(d+1)) := hrec (n+d)
        _ = L (((L : E → E)^[d]) (w n)) +
              (∑ k ∈ Finset.range d, L (((L : E → E)^[d-(k+1)]) (u (n+(k+1))))) +
                u (n+(d+1)) := by rw [ih, map_add, map_sum]
        _ = _ := by
          rw [Function.iterate_succ_apply', Finset.sum_range_succ, Nat.sub_self,
            Function.iterate_zero_apply, add_assoc]
          refine congrArg (fun S : E => L (((L : E → E)^[d]) (w n)) + (S + u (n+(d+1))))
            (Finset.sum_congr rfl fun k hk => ?_)
          have hkd := Finset.mem_range.mp hk
          rw [show d+1-(k+1) = (d-(k+1))+1 by omega, Function.iterate_succ_apply']
  have hfull (n : ℕ) : w n =
      ∑ k ∈ Finset.range (n+1), ((L : E → E)^[n-k]) (u k) := by
    simpa only [Nat.zero_add, Nat.add_zero, h0, Finset.sum_range_succ', Nat.sub_zero, add_comm]
      using hexpand 0 n
  let B := ∑' j, (8:ℝ)^j * b j
  have hb (j : ℕ) : 0 ≤ b j := (norm_nonneg _).trans (hu j)
  have hB : 0 ≤ B := tsum_nonneg fun j => mul_nonneg (by positivity) (hb j)
  have hsum (S : Finset ℕ) : (∑ j ∈ S, (8:ℝ)^j * b j) ≤ B :=
    hbs.sum_le_tsum S fun j _ => mul_nonneg (by positivity) (hb j)
  have herror (n d : ℕ) (hd : d ≤ n) : ‖w (n+d) - ((L : E → E)^[d]) (w n)‖ ≤ B := by
    rw [hexpand n d, add_sub_cancel_left]
    calc
      _ ≤ ∑ k ∈ Finset.range d, ‖((L : E → E)^[d-(k+1)]) (u (n+(k+1)))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range d, (8:ℝ)^(n+(k+1)) * b (n+(k+1)) := by
        refine Finset.sum_le_sum fun k _ => (hnorm _ _).trans ?_
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (hu _)
          (norm_nonneg _) (by positivity)
      _ = ∑ j ∈ (Finset.range d).image (fun k => n+(k+1)), (8:ℝ)^j * b j := by
        have hinj : Function.Injective (fun k : ℕ => n+(k+1)) := by
          intro p q he
          change n+(p+1) = n+(q+1) at he
          omega
        rw [Finset.sum_image hinj.injOn]
      _ ≤ B := hsum _
  have hpair (n k : ℕ) (hk : k ≤ n) :
      ⟪w n,((L : E → E)^[n-k]) (u k)⟫_ℝ ≤ (|C|+B) * b k := by
    let d := n-k
    let e := w (n+d) - ((L : E → E)^[d]) (w n)
    have hd : ‖e‖ ≤ B := herror n d (Nat.sub_le ..)
    have he : ((L : E → E)^[n-k]) (w n) = w (n+d) - e := (sub_sub_cancel _ _).symm
    rw [hmove, he, inner_sub_left]
    calc
      _ ≤ |⟪w (n+d),u k⟫_ℝ| + |⟪e,u k⟫_ℝ| :=
        by
          rw [sub_eq_add_neg]
          exact add_le_add (le_abs_self _) (neg_le_abs _)
      _ ≤ |C| * b k + B * b k := by
        refine add_le_add ((ht _ _ (by omega)).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (hb k))) ?_
        rw [← Real.norm_eq_abs]
        exact (norm_inner_le_norm e (u k)).trans (mul_le_mul hd (hu k) (norm_nonneg _) hB)
      _ = _ := (add_mul ..).symm
  refine ⟨Real.sqrt ((|C|+B)*B), fun n => ?_⟩
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (mul_nonneg (add_nonneg (abs_nonneg _) hB) hB), ← real_inner_self_eq_norm_sq]
  conv_lhs => rw [show ⟪w n,w n⟫_ℝ =
    ⟪w n,∑ k ∈ Finset.range (n+1), ((L : E → E)^[n-k]) (u k)⟫_ℝ from
      congrArg (fun y => ⟪w n,y⟫_ℝ) (hfull n)]
  rw [inner_sum]
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), (|C|+B) * b k :=
      Finset.sum_le_sum fun k hk => hpair n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = (|C|+B) * ∑ k ∈ Finset.range (n+1), b k := (Finset.mul_sum ..).symm
    _ ≤ (|C|+B)*B := by
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k _ => ?_).trans (hsum _))
        (add_nonneg (abs_nonneg _) hB)
      exact le_mul_of_one_le_left (hb k) (one_le_pow₀ (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Dyadic
end
