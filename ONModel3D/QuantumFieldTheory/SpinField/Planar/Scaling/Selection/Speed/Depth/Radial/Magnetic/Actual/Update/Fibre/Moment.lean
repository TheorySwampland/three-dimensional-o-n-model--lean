module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Product
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite response moments under the original law. The test and the
potential have separate scales, so the estimate also applies after
normalizing an unbounded test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre

open Finset PowerSeries UniqueCFT.Report
open Chain.Scale.Report.Gain.Carrier.Balance
open scoped Classical

variable {X I : Type} [Fintype X] {p : Law X} {f E : X → ℝ}
    {k n : ℕ} {M L : ℝ}

def price (n : ℕ) : ℝ :=
  2*(1 + n * ∑ i : Fin n, price i.val)
termination_by n
decreasing_by exact i.isLt

theorem price_nonneg (n : ℕ) : 0 ≤ price n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h : 0 ≤ ∑ i : Fin n, price i.val := sum_nonneg fun i _ => ih _ i.isLt
    rw [price]
    positivity

theorem division (p : Law X) (u : X → I) (n : ℕ) (E f : X → ℝ) (x : X) :
    response p u n E f x = coeff n (raw p u E f x) -
      ∑ i : Fin n, response p u i.val E f x * coeff (n-i.val) (raw p u E 1 x) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => response p u i E f x * coeff (n-i) (raw p u E 1 x))]
  exact Meet.Taylor.recursion _ _ _ _

theorem moment (u : X → I) (hk : 0 < k)
    (hf : Moment p (2^(n+1)*k) M f) (hE : Moment p (2^(n+1)*k) L E) :
    Moment p k (price n*M*L^n) (response p u n E f) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    have hM := hf.nonneg
    have hL := hE.nonneg
    have hf₀ : Moment p (2*k) M f := by
      simpa only [pow_one] using weaken hf (by omega : 1 ≤ n+1)
    rw [pow_succ,mul_assoc] at hf hE
    have he := raw_moment u hk hf₀ hE
    let P := ∑ i : Fin n, price i.val
    have hP : 0 ≤ P := sum_nonneg fun _ _ => price_nonneg _
    let G (i : Fin n) (x : X) := response p u i.val E f x * coeff (n-i.val) (raw p u E 1 x)
    have hi (i : Fin n) (_ : i ∈ univ) : Moment p k (P*M*L^n) (G i) := by
      have h₁ := ih i.val i.isLt (k := 2*k) (by omega)
        (weaken hf i.isLt) (weaken hE i.isLt)
      have h₂ := denominator u (by omega : 0 < 2*k) (weaken hE (Nat.sub_le n i.val))
      have hj : price i.val ≤ P := single_le_sum (f := fun j : Fin n => price j.val)
        (fun _ _ => price_nonneg _) (mem_univ i)
      refine (product h₁ h₂).mono ?_
      rw [mul_assoc,← pow_add,Nat.add_sub_of_le i.isLt.le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj hM) (pow_nonneg hL _)
    rw [show response p u n E f = fun x => coeff n (raw p u E f x) -
      ∑ i : Fin n, G i x from funext (division p u n E f)]
    refine (he.sub (Moment.sum univ hk (by positivity) hi) hk).mono ?_
    rw [card_univ,Fintype.card_fin,price]
    unfold P
    exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre
end
