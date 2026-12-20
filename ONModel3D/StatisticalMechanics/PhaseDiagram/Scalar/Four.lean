module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Pair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The four possible classes of a scalar current. A tested edge
has signed coefficients before spin integration, as in scalar-phase/README.md
(5) and scalar-phase/finite.md, lines 15–52. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter
open scoped Topology

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.Ising
open scoped InnerProductSpace

abbrev Test := C(SpinConfiguration 1,ℝ)
abbrev Spins := SpinConfiguration 1
abbrev State := ProbabilityMeasure Spins
abbrev Digit := Fin 4
abbrev Line := LatticeBond → Digit

def weight4 (β : ℝ) : Digit → ℝ :=
  ![1, β, Real.cosh β - 1, Real.sinh β - β]

theorem weight4_pos {β : ℝ} (hb : 0 < β) (a : Digit) : 0 < weight4 β a := by
  fin_cases a
  · exact zero_lt_one
  · exact hb
  · exact sub_pos.mpr (Real.one_lt_cosh.mpr hb.ne')
  · exact sub_pos.mpr (Real.self_lt_sinh_iff.mpr hb)

def factor (β : ℝ) (e : LatticeBond) (a : Digit) : Test :=
  ⟨fun σ => weight4 β a * (bondValue 1 e σ)^a.val *
    Real.exp (-(β * bondValue 1 e σ)),by fun_prop⟩

theorem factor_apply (β : ℝ) (e : LatticeBond) (a : Digit) (σ : Spins) :
    factor β e a σ = weight4 β a * (bondValue 1 e σ)^a.val *
      Real.exp (-(β * bondValue 1 e σ)) := rfl

theorem bond_abs (e : LatticeBond) (σ : Spins) : |bondValue 1 e σ| = 1 := by
  rw [← pair_bond,pair_apply,abs_mul,abs_coordinate,abs_coordinate,one_mul]

theorem bond_sign (e : LatticeBond) (σ : Spins) :
    bondValue 1 e σ = 1 ∨ bondValue 1 e σ = -1 :=
  (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (bond_abs e σ)

theorem factor_sum (β : ℝ) (e : LatticeBond) (σ : Spins) :
    ∑ a, factor β e a σ = 1 := by
  have h : ∑ a : Digit, weight4 β a * bondValue 1 e σ ^ a.val =
      Real.exp (β * bondValue 1 e σ) := by
    rw [Fin.sum_univ_four]
    rcases bond_sign e σ with h | h
    · rw [h,mul_one,← Real.cosh_add_sinh]
      norm_num [weight4, -Real.cosh_add_sinh, -Real.cosh_sub_sinh]
      ring
    · rw [h,mul_neg_one,← Real.cosh_sub_sinh]
      norm_num [weight4, -Real.cosh_add_sinh, -Real.cosh_sub_sinh]
      ring
  simp only [factor_apply,← Finset.sum_mul,h,← Real.exp_add,add_neg_cancel,Real.exp_zero]

theorem singleton_exchange (β : ℝ) (e : LatticeBond) (σ τ : Spins) :
    factor β e 1 σ * factor β e 0 τ - factor β e 0 σ * factor β e 1 τ =
      β * (bondValue 1 e σ - bondValue 1 e τ) := by
  have he : factor β e 1 σ * factor β e 0 τ - factor β e 0 σ * factor β e 1 τ =
      β * (bondValue 1 e σ - bondValue 1 e τ) *
        Real.exp (-(β * bondValue 1 e σ) + -(β * bondValue 1 e τ)) := by
    rw [Real.exp_add]
    norm_num [factor_apply,weight4]
    ring
  rw [he]
  rcases bond_sign e σ with h | h <;> rcases bond_sign e τ with k | k <;>
    simp [h,k]

theorem factor_insert (β : ℝ) (e : LatticeBond) (σ : Spins) :
    factor β e 2 σ = (Real.cosh β - 1) * factor β e 0 σ := by
  rcases bond_sign e σ with h | h <;> norm_num [factor_apply,weight4,h]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
