module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Positive
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.LinearCombination

/-! The exchange energy with an imaginary rotation on each edge, as in
center-plane/tilt-cost.md, lines 38–47. It is a nonnegative combination of
circular monomials, so inserting edges increases the twisted integral -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.AngularCharge
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open scoped ComplexOrder ComplexConjugate InnerProductSpace

variable {N : ℕ+} {i j : Fin N}


/-- The energy of one edge after an imaginary rotation. -/
def edge (i j : Fin N) (a : ℝ) (s t : Spin N) : ℂ :=
  (⟪s.val, t.val⟫_ℝ + (Real.cosh a - 1) * contact i j s t : ℝ) +
    Complex.I * (Real.sinh a * wedge i j s t : ℝ)

theorem edge_zero (i j : Fin N) (s t : Spin N) : edge i j 0 s t = (⟪s.val, t.val⟫_ℝ : ℝ) := by
  simp [edge]

theorem edge_expand (h : i ≠ j) (a : ℝ) (s t : Spin N) :
    edge i j a s t = (∑ k ∈ (Finset.univ.erase i).erase j, (s.val k : ℂ) * (t.val k : ℂ)) +
      ((Real.exp a / 2 : ℝ) : ℂ) * (conj (coord i j s) * coord i j t) +
      ((Real.exp (-a) / 2 : ℝ) : ℂ) * (coord i j s * conj (coord i j t)) := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩
  have hi : ⟪s.val, t.val⟫_ℝ = (∑ k ∈ (Finset.univ.erase i).erase j, s.val k * t.val k) +
      contact i j s t := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ hj]
    simp only [star_trivial, contact]
    ring
  have hc : conj (coord i j s) * coord i j t =
      ((contact i j s t : ℝ) : ℂ) + Complex.I * ((wedge i j s t : ℝ) : ℂ) := by
    simp only [coord, contact, wedge, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination (-(s.val j : ℂ) * (t.val j : ℂ)) * Complex.I_mul_I
  have hd : coord i j s * conj (coord i j t) =
      ((contact i j s t : ℝ) : ℂ) - Complex.I * ((wedge i j s t : ℝ) : ℂ) := by
    simp only [coord, contact, wedge, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination (-(s.val j : ℂ) * (t.val j : ℂ)) * Complex.I_mul_I
  rw [hc, hd, edge, hi, Real.cosh_eq, Real.sinh_eq]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
