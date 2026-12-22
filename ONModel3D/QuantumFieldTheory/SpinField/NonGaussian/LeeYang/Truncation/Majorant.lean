module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Even

/-! Make the error bound additive in nonnegative inserted moments before taking a sum over probe positions. The ordinary series stays fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation

open Polynomial Filter Set
open scoped Topology
open Complex (I)
open StatisticalMechanics.LeeYang
open Pole (Resolves blade)
variable {p q u : ℝ[X]} {d n k : ℕ} {s t r R A B : ℝ} {z : ℂ}

variable {a b c : ℕ → ℝ}

theorem jet_add (a b c : ℕ → ℝ) (n : ℕ) :
    jet a (b+c) n = jet a b n + jet a c n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [jet_eq,jet_eq a b,jet_eq a c,Pi.add_apply]
    have he (i) (hi : i ∈ Finset.range n) := ih i (Finset.mem_range.mp hi)
    rw [Finset.sum_congr rfl (fun i hi => congrArg (· * a (n-i)) (he i hi))]
    simp only [add_mul,Finset.sum_add_distrib]
    ring

def positivePart (b : ℕ → ℝ) (n : ℕ) := if Even n then b (n/2) / (n/2).factorial else 0

theorem positive_cont : Continuous positivePart := by
  apply continuous_pi
  intro n
  unfold positivePart
  split <;> fun_prop

theorem norm_pack (hb : 0 ≤ b) (n : ℕ) : |pack b n| = positivePart b n := by
  have hh : 0 ≤ b (n/2) := hb _
  unfold pack positivePart
  split
  · rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by positivity)]
  exact abs_zero

def envelope (a b : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, jet (fun j => -|pack a j|) (positivePart b) i

theorem envelope_cont (n : ℕ) :
    Continuous (fun x : (ℕ → ℝ) × (ℕ → ℝ) => envelope x.1 x.2 n) := by
  have ha : Continuous (fun a : ℕ → ℝ => fun i => -|pack a i|) :=
    continuous_pi fun i => ((continuous_apply i).comp pack_cont).abs.neg
  exact continuous_finsetSum _ fun i _ =>
    (jet_cont i).comp ((ha.comp continuous_fst).prodMk (positive_cont.comp continuous_snd))

theorem envelope_bound (a : ℕ → ℝ) (hb : 0 ≤ b) (n : ℕ) :
    size (pack a) (pack b) n ≤ envelope a b n := by
  have he (k : ℕ) : |jet (pack a) (pack b) k| ≤
      jet (fun j => -|pack a j|) (positivePart b) k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rw [jet_eq,jet_eq (fun j => -|pack a j|)]
      simp only [mul_neg,Finset.sum_neg_distrib,sub_neg_eq_add]
      refine (abs_sub _ _).trans (add_le_add (norm_pack hb k).le
        ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j hj => ?_)))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (ih j (Finset.mem_range.mp hj)) (abs_nonneg _)
  exact Finset.sum_le_sum fun i _ => he i

theorem envelope_add (a b c : ℕ → ℝ) (n : ℕ) :
    envelope a (b+c) n = envelope a b n + envelope a c n := by
  have he : positivePart (b+c) = positivePart b + positivePart c := by
    funext i
    simp only [positivePart,Pi.add_apply,add_div]
    split <;> simp
  simp only [envelope,he,jet_add,Finset.sum_add_distrib]

theorem envelope_scale (a b : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    envelope a (fun j => s*b j) n = s * envelope a b n := by
  have he : positivePart (fun j => s*b j) = fun i => s * positivePart b i := by
    funext i
    unfold positivePart
    split <;> simp [mul_div_assoc]
  simp only [envelope,he,jet_scale,Finset.mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation
end
