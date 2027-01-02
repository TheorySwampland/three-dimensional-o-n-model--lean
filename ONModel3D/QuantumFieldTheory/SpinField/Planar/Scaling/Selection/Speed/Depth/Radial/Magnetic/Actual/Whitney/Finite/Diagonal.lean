module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite.Statement
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring

/-! Group the two successive formal expansions by their total degree. The indexing works with arbitrary series for the second variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite

open Finset UniqueCFT.Report PowerSeries
open Meet.Taylor (response series partition)
open WordJet (read)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)


theorem divide_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) (a : ℝ) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by
  simp only [div_eq_mul_inv,sum_mul]

def diagonal (A : ℕ → PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ∑ i ∈ range (n+1), coeff (n-i) (A i) / i.factorial

theorem diagonal_coeff (A : ℕ → PowerSeries ℝ) (n : ℕ) :
    coeff n (diagonal A) = ∑ i ∈ range (n+1), coeff (n-i) (A i) / i.factorial :=
  coeff_mk ..

theorem diagonal_mul (A : ℕ → PowerSeries ℝ) (F : PowerSeries ℝ) :
    diagonal (fun i => A i * F) = diagonal A * F := by
  ext n
  rw [diagonal_coeff,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let u (i j : ℕ) := coeff j (A i) * coeff (n-i-j) F / i.factorial
  symm
  refine Eq.trans ?_ ((sum_range_diag_flip (n+1) u).trans ?_)
  · refine sum_congr rfl fun i hi => ?_
    rw [diagonal_coeff,sum_mul]
    refine sum_congr rfl fun j hj => ?_
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    dsimp [u]
    rw [show n-j-(i-j) = n-i by omega]
    ring
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,divide_sum,
    show n+1-i = n-i+1 by omega]

theorem read_diagonal (d : ℕ) (A : ℕ → PowerSeries ℝ) :
    read d (diagonal A) = ∑ i ∈ range (d+1), read (d-i) (A i) / i.factorial := by
  simp only [WordJet.read,diagonal_coeff]
  refine (sum_range_diag_flip (d+1) fun i j => coeff j (A i) / i.factorial).trans ?_
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [show d+1-i = d-i+1 by omega,divide_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite
end
