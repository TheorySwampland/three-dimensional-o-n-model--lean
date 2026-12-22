module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Removal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Pair

/-! The first-step identity for the absolute holding time of an ordinary
XY bridge, including a possible direct pairing to its terminal label.
See `os/vector/suffix.md`, (3), and `non-gaussianity/clock/active.md`, (2).
The integral variable is the time *left* at the current vertex after the
first holding interval. Distinct labels may be located at the same vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open StatisticalMechanics.PhaseDiagram XY XY.Current

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

namespace Sector

theorem jump_sum (a : I) (F : I → ℝ) :
    (∑ j, g.jump a j * F j) =
      ∑ d with g.tail d = a, rate g.coupling d * F (g.head d) := by
  simp only [Graph.jump,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : g.tail d = a
  · simp [hd,ite_mul]
  · simp [hd]

/-- Recursion with one distinguished positive label and arbitrary additional
legs. The first term counts the possible negative terminal labels at `a`. -/
theorem tagged_step (q : I → ℝ) (hq : 0 ≤ q) (p n : I → ℕ) (a : I) :
    tagged g q (p + Pi.single a 1) n =
      (n a : ℝ) * (∫ t in (0 : ℝ)..q a,
        tagged g (Function.update q a t) p (n - Pi.single a 1)) +
      ∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a,
        tagged g (Function.update q a t) (p + Pi.single j 1) n := by
  rw [jump_sum]
  have hs := (hasSum_stop g hq p n a).add
    (hasSum_sum (s := Finset.univ.filter fun d => g.tail d = a) fun d hd =>
      hasSum_arrow g hq p n a d (Finset.mem_filter.mp hd).2)
  exact (hasSum_term g hq _ _).unique (hs.congr_fun (allocate g q p n a))

theorem tagged_pair {q : I → ℝ} (hq : 0 ≤ q) (a b x : I) :
    tagged g q (Pi.single b 1 + Pi.single a 1) (Pi.single x 1 + Pi.single x 1) =
      pairSource g q a b x := by
  rw [tagged,ratePower_add,ratePower_add,monomial_mul,monomial_mul]
  simp only [ratePower_single,monomial_single,pow_one,Function.comp_apply]
  rw [Real.mul_self_sqrt (hq x),mul_comm (Real.sqrt (q b)),mul_comm (evaluation b),← sq]
  rfl

theorem integral_tagged_pair {q : I → ℝ} (hq : 0 ≤ q) (u a b x : I) :
    (∫ t in (0 : ℝ)..q u, tagged g (Function.update q u t)
        (Pi.single b 1 + Pi.single a 1) (Pi.single x 1 + Pi.single x 1)) =
      ∫ t in (0 : ℝ)..q u, pairSource g (Function.update q u t) a b x := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (show 0 ≤ q u from hq u)] at ht
  refine tagged_pair g ?_ a b x
  intro i
  by_cases h : i = u
  · subst i
    rw [Function.update_self]
    exact ht.1
  · rw [Function.update_of_ne h]
    exact hq i

end Sector

open Sector

/-- One ordinary chain. A visit to the endpoint can be followed by a
further step, so the continuation term is retained even when `a = b`. -/
theorem source_step (q : I → ℝ) (hq : 0 ≤ q) (a b : I) :
    source g q a b =
      (if a = b then ∫ t in (0 : ℝ)..q a, vacuum g (Function.update q a t) else 0) +
      ∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a, source g (Function.update q a t) j b := by
  have hs := tagged_step g q hq 0 (Pi.single b 1) a
  simp only [zero_add,tagged_single] at hs
  rw [hs]
  congr 1
  by_cases h : a = b
  · subst a
    have he : (Pi.single b 1 : I → ℕ) - Pi.single b 1 = 0 := by
      funext i
      exact Nat.sub_self _
    simp [he,tagged_zero]
  · simp [h]

/-- Two positive labels and two negative labels at `x`. Dividing by two
accounts for both choices of terminal label on reaching `x`. -/
theorem pairSource_step (q : I → ℝ) (hq : 0 ≤ q) (a b x : I) :
    pairSource g q a b x / 2 =
      (if a = x then ∫ t in (0 : ℝ)..q a, source g (Function.update q a t) b x else 0) +
      ∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a, pairSource g (Function.update q a t) j b x / 2 := by
  have hs := tagged_step g q hq (Pi.single b 1) (Pi.single x 1 + Pi.single x 1) a
  rw [tagged_pair g hq] at hs
  simp_rw [integral_tagged_pair g hq] at hs
  rw [hs,add_div,Finset.sum_div]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · by_cases h : a = x
    · subst a
      have he : (Pi.single x 1 : I → ℕ) + Pi.single x 1 - Pi.single x 1 = Pi.single x 1 := by
        funext i
        exact Nat.add_sub_cancel _ _
      simp only [Pi.add_apply,Pi.single_eq_same,he,tagged_single,
        ite_true,Nat.cast_add,Nat.cast_one]
      ring
    · simp [h]
  · rw [intervalIntegral.integral_div,mul_div_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
