module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Mixed moment separation makes the outer contribution cancel from
the posterior at each prescribed order. The constant is independent
of the sets of records and observation values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre

open Finset hiding expect
open PowerSeries UniqueCFT.Report
open Chain.Scale.Report.Gain.Carrier.Balance
open scoped Classical

def cost (n : ℕ) : ℝ :=
  2*(2*(((n:ℝ)+1) + ((n:ℝ)+1)*(3^n*((n:ℝ)+1))) +
    n * (2^n * ∑ i : Fin n, cost i.val))
termination_by n
decreasing_by exact i.isLt

theorem cost_nonneg (n : ℕ) : 0 ≤ cost n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h : 0 ≤ ∑ i : Fin n, cost i.val := sum_nonneg fun i _ => ih _ i.isLt
    rw [cost]
    positivity

variable {X I : Type} [Fintype X] {p : Law X} {u : X → I}
    {n k : ℕ} {A B f : X → ℝ} {M ε : ℝ}

theorem recursion (p : Law X) (u : X → I) (A B f : X → ℝ) (n : ℕ) (x : X) :
    response p u n (A+B) f x - response p u n A f x =
      (coeff n (error p u A B f x) - coeff n (series p u A f x * error p u A B 1 x)) -
        ∑ i : Fin n, coeff (n-i.val) (raw p u (A+B) 1 x) *
          (response p u i.val (A+B) f x - response p u i.val A f x) := by
  have he := congrArg (coeff n) (equation p u A B f x)
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,
    Nat.sub_self,raw_unit,mul_one,map_sub,map_sub,← Fin.sum_univ_eq_sum_range] at he
  rw [← he,eq_sub_iff_add_eq,add_comm]
  refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
  rw [map_sub,mul_comm]
  rfl

private theorem earlier (hk : 0 < k) (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hA : ∀ y, |A y| ≤ M) (hB : ∀ y, |B y| ≤ M)
    (h : ∀ i < n, Moment p k (cost i*M^(i+1)*ε)
      (fun x => response p u i (A+B) f x - response p u i A f x)) :
    Moment p k (n * (2^n * ∑ i : Fin n, cost i.val) * M^(n+1)*ε)
      (fun x => ∑ i : Fin n, coeff (n-i.val) (raw p u (A+B) 1 x) *
        (response p u i.val (A+B) f x - response p u i.val A f x)) := by
  let D := ∑ i : Fin n, cost i.val
  have hD : 0 ≤ D := sum_nonneg fun _ _ => cost_nonneg _
  have hm := zero_le_one.trans hM
  refine (Moment.sum univ (F := fun i : Fin n => fun x =>
    coeff (n-i.val) (raw p u (A+B) 1 x) *
      (response p u i.val (A+B) f x - response p u i.val A f x)) hk
    (show 0 ≤ (2^n*D)*M^(n+1)*ε by positivity) ?_).mono ?_
  · intro i _
    have hab (y) : |(A+B) y| ≤ 2*M := (abs_add_le _ _).trans
      ((add_le_add (hA y) (hB y)).trans_eq (two_mul _).symm)
    refine ((h i.val i.isLt).mul (g := fun x => coeff (n-i.val) (raw p u (A+B) 1 x))
      (by positivity : 0 ≤ (2*M)^(n-i.val)) (fun x => raw_bound p u (by positivity) hab x _)).mono ?_
    have hi : cost i.val ≤ D := single_le_sum (f := fun j : Fin n => cost j.val)
      (fun _ _ => cost_nonneg _) (mem_univ i)
    have hc := cost_nonneg i.val
    rw [mul_pow,show n+1 = n-i.val+(i.val+1) by omega,pow_add M (n-i.val) (i.val+1)]
    refine le_trans ?_ (le_of_eq (show
        2^n * M^(n-i.val) * (D*M^(i.val+1)*ε) = _ by ring))
    gcongr
    · norm_num
    omega
  rw [card_univ,Fintype.card_fin]
  unfold D
  exact le_of_eq (by ring)

theorem cancel (hk : 0 < k) (hM : 1 ≤ M)
    (hA : ∀ y, |A y| ≤ M) (hB : ∀ y, |B y| ≤ M) (hf : ∀ y, |f y| ≤ M)
    (hu : Mixed p u n k ε A B 1) (hg : Mixed p u n k ε A B f) :
    Moment p k (cost n*M^(n+1)*ε)
      (fun x => response p u n (A+B) f x - response p u n A f x) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hε := hu.nonneg
    have h₀ := earlier (n := n) (f := f) (p := p) (u := u) hk hM hε hA hB
      (fun i hi => ih i hi (hu.lower hi.le) (hg.lower hi.le))
    have h₁ := (hg.error_bound hk).sub (convolution_bound hu hk hM hA hf) hk
    conv =>
      arg 4
      ext x
      rw [recursion]
    refine (h₁.sub h₀ hk).mono ?_
    rw [cost]
    have h₂ := one_le_pow₀ hM (n := n+1)
    nlinarith only [mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ ((n:ℝ)+1)*ε by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre
end
