module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Positive.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Avg
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Ready

/-! Split the assignment of the extra negative leg and exchange both
replicas when that leg is on the second sheet. The same normalization
multiplies all eight assignments, for arbitrary signed shell doses. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open NonGaussian Replica
open Collision.Ring (Stack spinUnit spinUnit_pos scaled)

variable (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Γ : Ring.Gauge) (B : ℝ) (P N : List Site) (u : ℝ)

private def multiplier : ℝ :=
  spinUnit z n ^ (P.length + 1 + 1 + (N.length + 1)) /
    Layer.vacuum ν (S.field z n) Finset.univ / 2 ^ (P.length + N.length) /
      normalAt Γ B N.length / Γ.rate u

private theorem fixed_eq (p q v : Site) (a b c : Bool) :
    multiplier S ν z n Γ B P N u *
      Odd.Positive.fixed ν (Layer.total (S.field z n) Finset.univ) P N p q v a b c =
    foldedAt S ν z n Γ B P N [(a,p),(b,q)] [(c,v)] / Γ.rate u := by
  simp only [multiplier, Odd.Positive.fixed, foldedAt, avg, Stack.read, scaled, Layer.read,
    List.cons_append, List.nil_append, List.length_cons, Probe.assign_length,
    ← Finset.sum_div, ← Finset.mul_sum]
  ring

private theorem normalized_pair (p q v : Site) (a b : Bool) :
    multiplier S ν z n Γ B P N u *
      Odd.Positive.pair ν (Layer.total (S.field z n) Finset.univ) P (v::N) p q a b =
    foldedAt S ν z n Γ B P N [(!a,p),(!b,q)] [(true,v)] / Γ.rate u +
    foldedAt S ν z n Γ B P N [(a,p),(b,q)] [(true,v)] / Γ.rate u := by
  rw [Odd.Positive.split, mul_add, fixed_eq, fixed_eq]
  have he := folded_swap_at S ν z n Γ B P N [(a,p),(b,q)] [(false,v)]
  change foldedAt S ν z n Γ B P N [(!a,p),(!b,q)] [(true,v)] = _ at he
  rw [he]

private theorem cancel {a b c d : ℝ}
    (h : |b + a + (a + b)| ≤ d + c + (c + d)) : |a + b| ≤ c + d := by
  rw [add_comm b a, ← two_mul, abs_mul, abs_of_pos zero_lt_two,
    add_comm d c, ← two_mul] at h
  exact le_of_mul_le_mul_left h zero_lt_two

theorem positive_at (S : Stack) {ν : State} (hν : IsFreeBoundaryState betaChi ν)
    (z : UnitFn) (n : ℕ) (Γ : Ring.Gauge) {B : ℝ} (hB : 0 < B) (P N : List Site)
    {u : ℝ} (hu : 0 < u) (p q v : Site) :
    |tripleAt S ν z n Γ B P N u p q v + surplusAt S ν z n Γ B P N u p q v| ≤
      mixedAt S ν z n Γ B P N u p q v + mixedAt S ν z n Γ B P N u q p v := by
  have hc : 0 < multiplier S ν z n Γ B P N u :=
    div_pos (div_pos (div_pos (div_pos (pow_pos (spinUnit_pos z n) _)
      (Layer.vacuum_pos ν _ _)) (pow_pos zero_lt_two _)) (normal_pos_at Γ hB _)) (Γ.pos hu)
  have h := mul_le_mul_of_nonneg_left
    (Odd.Positive.bound hν (Layer.total (S.field z n) Finset.univ) P (v::N) p q) hc.le
  rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc, mul_add, mul_add,
    normalized_pair, normalized_pair, normalized_pair, normalized_pair] at h
  simp only [Bool.not_true, Bool.not_false] at h
  rw [folded_perm_at S ν z n Γ B P N (List.Perm.swap (true,q) (false,p) [])
    (List.Perm.refl [(true,v)])] at h
  exact cancel h

theorem positive (S : Stack) {ν : State} (hν : IsFreeBoundaryState betaChi ν)
    (z : UnitFn) (n : ℕ) (Δ : ℝ) {B : ℝ} (hB : 0 < B) (P N : List Site)
    {u : ℝ} (hu : 0 < u) (p q v : Site) :
    |triple S ν z n Δ B P N u p q v + surplus S ν z n Δ B P N u p q v| ≤
      mixed S ν z n Δ B P N u p q v + mixed S ν z n Δ B P N u q p v :=
  positive_at S hν z n (Ring.homogeneous Δ) hB P N hu p q v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
end
