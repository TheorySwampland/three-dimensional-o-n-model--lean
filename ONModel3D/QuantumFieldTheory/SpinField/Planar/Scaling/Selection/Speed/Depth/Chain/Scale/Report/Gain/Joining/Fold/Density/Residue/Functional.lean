module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Residue.Kernel
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Apply the real cylinder error once per retained coefficient. Linearity combines the entire private record sum before the moment estimate is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue

open Finset Filter Real WordJet PowerSeries
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {Ω I : Type} [Fintype Ω]
    {q : Law Ω} {s : Finset I} {p : I → ℝ}
    {Y a : I → Ω → ℝ} {v : I → Direction} {B Z D η : ℝ} {i k r : ℕ}
    {h : (Ω → ℝ) →ₗ[ℝ] Direction}

def Estimate (q : Law Ω) (k r : ℕ) (η : ℝ) (h : (Ω → ℝ) →ₗ[ℝ] Direction) : Prop :=
  ∀ f : Ω → ℝ, ∀ D > (0:ℝ), Moment q r D f → testNorm k 1 (h f) ≤ η*D

def fee (k : ℕ) := ((k:ℝ)+1)^2

theorem fee_nonneg (k : ℕ) : 0 ≤ fee k := sq_nonneg _

omit [Fintype Ω] in
theorem coeff_sum (h : (Ω → ℝ) →ₗ[ℝ] Direction) (s : Finset I)
    (a : I → Ω → ℝ) (v : I → Direction) (n : ℕ) :
    coeff n (∑ t ∈ s, v t * h (a t)) =
      ∑ j ∈ range (n+1), coeff (n-j) (h (∑ t ∈ s, coeff j (v t) • a t)) := by
  simp only [map_sum,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,map_smul,smul_eq_mul]
  rw [sum_comm]

omit [Fintype Ω] in
theorem aggregate (hB : 0 ≤ B)
    (hv : ∀ i ≤ k, testNorm k 1 (h (∑ t ∈ s, coeff i (v t) • a t)) ≤ B) :
    testNorm k 1 (∑ t ∈ s, v t * h (a t)) ≤ fee k*B := by
  simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one,coeff_sum]
  refine (sum_le_sum (g := fun _ => ((k:ℝ)+1)*B) ?_).trans_eq ?_
  · intro n hn
    have hn' := mem_range_succ_iff.mp hn
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => B) ?_).trans ?_)
    · intro i hi
      exact (observe ((Nat.sub_le n i).trans hn')).trans (hv i ((mem_range_succ_iff.mp hi).trans hn'))
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hn') hB
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,fee,sq,mul_assoc]

theorem Estimate.transfer (hh : Estimate q k r η h) (hy : Reporting q s p Y)
    (hη : 0 ≤ η) (hZ : 0 < Z) (hD : 0 < D)
    (ha : ∀ i ∈ s, ∀ x, |a i x| ≤ Z*Y i x)
    (hv : ∑ t ∈ s, p t * testNorm k 1 (v t)^r ≤ D^r) :
    testNorm k 1 (∑ t ∈ s, v t * h (a t)) ≤ fee k*(η*(Z*D)) :=
  aggregate (by positivity) fun _ hi => hh _ _ (by positivity)
    (hy.moment hZ.le hD.le ha hv hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue
end
