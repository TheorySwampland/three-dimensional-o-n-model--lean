module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Clipping.Finite
import Mathlib.Tactic.Positivity

/-! Each product in finite Bayes division costs a doubling of the input
moment. All prices here are independent of the size of the alphabet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre

open Finset hiding expect
open UniqueCFT.Report PowerSeries
open Chain.Scale.Report.Gain.Carrier.Balance
open scoped Classical

variable {X I : Type} [Fintype X] {p : Law X} {f g : X → ℝ}
    {k n j : ℕ} {M L : ℝ}

theorem product (hf : Moment p (2*k) M f) (hg : Moment p (2*k) L g) :
    Moment p k (M*L) (fun x => f x*g x) := by
  let P : Meet.Pair := ⟨X,univ,p.mass,p.mass,fun x _ => (p.positive x).le,
    fun x _ => (p.positive x).le⟩
  have hs {h : X → ℝ} {N : ℝ} (hh : Moment p (2*k) N h) :
      Meet.Clipping.square P (fun x => h x^k) ≤ N^k := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨pow_nonneg hh.nonneg _,?_⟩
    have he := hh.bound
    rw [Nat.mul_comm 2 k] at he
    have hc (x : X) : |h x|^(k*2) = (h x^k)^2 := by rw [pow_mul,← abs_pow,sq_abs]
    simp only [hc] at he
    rw [pow_mul] at he
    exact he
  refine ⟨mul_nonneg hf.nonneg hg.nonneg,?_⟩
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul (hs hf) (hs hg) (Real.sqrt_nonneg _)
    (pow_nonneg hf.nonneg _))
  refine le_trans (le_of_eq ?_) (Meet.Clipping.weighted P (fun x => f x^k) (fun x => g x^k))
  change (∑ x : X, p.mass x * |f x * g x| ^ k) = ∑ x : X, p.mass x * |f x^k| * |g x^k|
  simp only [mul_pow,abs_mul,abs_pow,mul_assoc]

theorem halve (h : Moment p (2*k) M f) : Moment p k M f := by
  have hg : Moment p (2*k) 1 (fun _ => 1) :=
    Moment.uniform p _ zero_le_one (fun _ => abs_one.le)
  simpa only [mul_one] using product h hg

theorem weaken (h : Moment p (2^n*k) M f) (hj : j ≤ n) :
    Moment p (2^j*k) M f := by
  induction n, hj using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (halve h)

theorem power (h : Moment p (2^n*k) M f) :
    Moment p k (M^n) (fun x => f x^n) := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero]
    exact Moment.uniform _ _ zero_le_one (fun _ => abs_one.le)
  | succ n ih =>
    simp only [pow_succ,mul_assoc] at h ⊢
    refine product (ih h) ?_
    simpa only [pow_zero,one_mul] using weaken h (Nat.zero_le n)

theorem raw_moment (u : X → I) (hk : 0 < k)
    (hf : Moment p (2*k) M f) (hg : Moment p (2^n*(2*k)) L g) :
    Moment p k (M*L^n) (fun x => coeff n (raw p u g f x)) := by
  refine ((product hf (power hg)).post hk u).dom ?_
  intro x
  rw [raw_coeff,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n.factorial:ℝ)⁻¹)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _))

theorem denominator (u : X → I) (hk : 0 < k)
    (hg : Moment p (2^n*k) L g) :
    Moment p k (L^n) (fun x => coeff n (raw p u g 1 x)) := by
  refine ((power hg).post hk u).dom ?_
  intro x
  simp only [raw_coeff,Pi.one_apply,one_mul,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (n.factorial:ℝ)⁻¹)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre
