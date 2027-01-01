module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Read
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A smaller common test radius can be chosen after the two projections. Test each signed row by the sign of its coefficient before shrinking the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset Real TreeJet WordJet PowerSeries
open Wedge (Matches tolerance)
open scoped Classical Topology

variable {Ω I J O : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype O]
    {Q : Model Ω} {P : Kernel Ω I} {Y : Kernel Ω J} {T : Kernel Ω O}
    {k : ℕ} {r δ η M E B c : ℝ} {f : I → Direction} {u v : J → Direction}

variable {s : ℝ}

theorem reduce (hs : 0 ≤ s) (hr : s ≤ r) (k : ℕ) (v : Direction) :
    testNorm k s v ≤ testNorm k r v := by
  simp only [testNorm,radius_eq,abs_of_nonneg hs,abs_of_nonneg (hs.trans hr)]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hr i)
    (apply_nonneg ..)

theorem signed_sum (u : I → Direction)
    (h : ∀ a : I → Direction, (∀ i, testNorm k r (a i) ≤ 1) →
      testNorm k r (∑ i, u i * a i) ≤ E) :
    ∑ i, testNorm k r (u i) ≤ ((k:ℝ)+1)*E := by
  have hh (n : ℕ) (hn : n ≤ k) : ∑ i, |coeff n (u i)| * |r|^n ≤ E := by
    let b (i : I) : ℝ := if 0 ≤ coeff n (u i) then 1 else -1
    have hb (i) : testNorm k r (C (b i)) ≤ 1 := by
      rw [testNorm,radius_C,realNorm_eq]
      unfold b
      split <;> simp
    have he (i) : |coeff n (u i)| = coeff n (u i) * b i := by
      unfold b
      split
      · rename_i h'
        rw [abs_of_nonneg h',mul_one]
      · rename_i h'
        rw [abs_of_neg (lt_of_not_ge h'),mul_neg_one]
    have hc := (coeff_le_radius realNorm k r hn _).trans (h (fun i => C (b i)) hb)
    simp only [realNorm_eq,map_sum,coeff_mul_C,← he,abs_of_nonneg
      (sum_nonneg (s := univ) fun i _ => abs_nonneg (coeff n (u i))),sum_mul] at hc
    exact hc
  simp only [testNorm,radius_eq,realNorm_eq]
  rw [sum_comm]
  refine (sum_le_sum fun n hn => hh n (Nat.le_of_lt_succ (mem_range.mp hn))).trans_eq ?_
  simp [nsmul_eq_mul]

theorem smaller (hs : 0 ≤ s) (hr : s ≤ r)
    (h : Matches Q Y k r u (source Q P f Y) E) :
    Matches Q Y k s u (source Q P f Y) (((k:ℝ)+1)*E) := by
  let d := fun i => Expense.fiber Q P Y f i - Expense.entry Q Y u i
  have hh : ∑ i, testNorm k r (d i) ≤ ((k:ℝ)+1)*E := by
    refine signed_sum d fun a ha => ?_
    have he := h a ha
    rw [source,Expense.tested,Expense.scored,← sum_sub_distrib] at he
    simp only [d,sub_mul]
    exact he
  intro a ha
  rw [source,Expense.tested,Expense.scored]
  have hu : ∑ i, testNorm k s (d i) ≤ ((k:ℝ)+1)*E :=
    (sum_le_sum fun _ _ => reduce hs hr _ _).trans hh
  exact (Expense.test_difference ha zero_le_one hu).trans_eq (mul_one _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
