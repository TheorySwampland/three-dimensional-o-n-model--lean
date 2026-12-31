module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional product errors and a uniform price for the normalized
posterior coefficients, with no lower bound on a fibre probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre

open Finset hiding expect
open PowerSeries UniqueCFT.Report
open Chain.Scale.Report.Gain.Carrier.Balance
open scoped Classical

variable {X I : Type} [Fintype X] {p : Law X} {u : X → I}
    {n k : ℕ} {A B f : X → ℝ} {M ε : ℝ}

def Mixed (p : Law X) (u : X → I) (n k : ℕ) (ε : ℝ) (A B f : X → ℝ) : Prop :=
  ∀ i j : ℕ, i+j ≤ n →
    Moment p k ε (cov p u (fun y => f y*A y^i) (fun y => B y^j))

theorem Mixed.lower (h : Mixed p u n k ε A B f) {m : ℕ} (hm : m ≤ n) :
    Mixed p u m k ε A B f := fun i j hij => h i j (hij.trans hm)

theorem Mixed.nonneg (h : Mixed p u n k ε A B f) : 0 ≤ ε :=
  (h 0 0 (Nat.zero_le _)).nonneg

theorem Mixed.error_bound (h : Mixed p u n k ε A B f) (hk : 0 < k) :
    Moment p k (((n:ℝ)+1)*ε) (fun x => coeff n (error p u A B f x)) := by
  simp only [error_coeff]
  have hcard : ((n:ℝ)+1) = ((range (n+1)).card:ℝ) := by simp
  rw [hcard]
  apply Moment.sum _ hk h.nonneg
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have he (j : ℕ) : (j.factorial:ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)
  refine (h i (n-i) (by omega)).dom ?_
  intro x
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (i.factorial:ℝ)⁻¹*((n-i).factorial:ℝ)⁻¹)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_right (by positivity) (he _)).trans (he i))

theorem raw_bound (p : Law X) (u : X → I) (_hM : 0 ≤ M)
    (hA : ∀ y, |A y| ≤ M) (x : X) (n : ℕ) :
    |coeff n (raw p u A 1 x)| ≤ M^n := by
  rw [raw,Meet.Taylor.series_coeff]
  refine (slice p u x).abs_mean_bound fun y => ?_
  rw [Pi.one_apply,one_mul]
  exact (Meet.Taylor.factorial_le _ _).trans (pow_le_pow_left₀ (abs_nonneg _) (hA _) _)

theorem response_bound (p : Law X) (u : X → I) (hM : 0 ≤ M)
    (hA : ∀ y, |A y| ≤ M) (hf : ∀ y, |f y| ≤ M) (x : X) (n : ℕ) :
    |response p u n A f x| ≤ 3^n*M^(n+1) := by
  let q := slice p u x
  let E := fun y : ↥(fibre u x) => A y.val
  let F := fun y : ↥(fibre u x) => f y.val
  have he : ‖E‖ ≤ M := (pi_norm_le_iff_of_nonneg hM).mpr fun y => by
    rw [Real.norm_eq_abs]; exact hA _
  have ht : ‖F‖ ≤ M := (pi_norm_le_iff_of_nonneg hM).mpr fun y => by
    rw [Real.norm_eq_abs]; exact hf _
  change |coeff n (Meet.Taylor.response q E F)| ≤ _
  rw [← Meet.Coefficient.row_apply,← Real.norm_eq_abs,pow_succ,← mul_assoc]
  refine ((Meet.Coefficient.row q n (fun _ => E)).le_opNorm_of_le ht).trans
    (mul_le_mul_of_nonneg_right ?_ hM)
  refine ((Meet.Coefficient.row q n).le_opNorm (fun _ => E)).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin]
  exact mul_le_mul (Meet.Coefficient.row_norm q n) (pow_le_pow_left₀ (norm_nonneg _) he n)
    (by positivity) (by positivity)

theorem convolution_bound (h : Mixed p u n k ε A B 1) (hk : 0 < k)
    (hM : 1 ≤ M) (hA : ∀ y, |A y| ≤ M) (hf : ∀ y, |f y| ≤ M) :
    Moment p k (((n:ℝ)+1)*((3^n*M^(n+1))*(((n:ℝ)+1)*ε)))
      (fun x => coeff n (series p u A f x * error p u A B 1 x)) := by
  have hε := h.nonneg
  have hm := zero_le_one.trans hM
  simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (Moment.sum (range (n+1)) (F := fun i x =>
    coeff i (series p u A f x) * coeff (n-i) (error p u A B 1 x)) hk
    (show 0 ≤ (3^n*M^(n+1))*(((n:ℝ)+1)*ε) by positivity) ?_).mono ?_
  · intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    refine ((((h.lower (Nat.sub_le n i)).error_bound hk).mono
      (show (((n-i:ℕ):ℝ)+1)*ε ≤ ((n:ℝ)+1)*ε by gcongr; omega)).mul
      (g := fun x => coeff i (series p u A f x)) (by positivity) ?_)
    intro x
    refine (response_bound p u hm hA hf x i).trans ?_
    gcongr
    norm_num
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre
end
