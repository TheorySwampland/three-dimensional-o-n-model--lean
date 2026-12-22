module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Comparison
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The qualified radius supplies a fixed-ratio lower bound for all
cross-window charge kernels. Only the record at the current radius
enters the argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}

open Qualification (amplitude amplitude_pos amplitude_antitone amplitude_logConvex)

variable {ρ C : ℝ}

/-- Propagate from the dyadic half-radius. The constant is uniform
over the qualifying indices and may depend on the fixed multiplier. -/
theorem amplitude_multiple (hν : IsFreeBoundaryState betaChi ν)
    (ρ : ℝ) (hC : 1 ≤ C) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ i : ℕ, 1 ≤ i →
      Charge.Regular (amplitude ν) (-ρ) C (2^i) →
        c * amplitude ν (2^i) ≤ amplitude ν (L * 2^i) := by
  have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  obtain ⟨c,hc,h⟩ := Threshold.propagate_lower (fun r => (amplitude_pos hν r).le)
    (amplitude_antitone hν) (amplitude_logConvex hν)
    (a := 1) (b := C * ((1:ℝ)/2)^(-ρ)) zero_lt_one (by positivity) (L*2)
  refine ⟨c,hc,fun i hi hr => ?_⟩
  cases i with
  | zero => omega
  | succ j =>
    rw [pow_succ'] at hr ⊢
    have hh := hr (2^j) (by exact Nat.one_le_pow _ _ (by decide)) (by omega)
    rw [show ((↑(2^j : ℕ) : ℝ) / ↑(2 * 2^j : ℕ)) = 1 / 2 by
      push_cast
      field_simp] at hh
    rw [← Nat.mul_assoc]
    exact h _ _ (amplitude_pos hν _) hh (by rw [one_mul])

/-- Compare the axial amplitude to the actual displacement of every
pair in the two windows. -/
theorem kernel_lower (hν : IsFreeBoundaryState betaChi ν)
    (hpos : ∀ z : Site, Charge.axial ν (∑ i, (z i).natAbs) ≤ Charge.kernel ν z)
    (ρ : ℝ) (hC : 1 ≤ C) (B : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ i : ℕ, 1 ≤ i →
      Charge.Regular (amplitude ν) (-ρ) C (2^i) →
        ∀ x ∈ near (2^i), ∀ y ∈ far B (2^i),
          c * amplitude ν (2^i)^2 ≤ Charge.kernel ν (y-x) := by
  obtain ⟨d,hd,h⟩ := amplitude_multiple hν ρ hC (6 * extent B)
  refine ⟨d^2, by positivity, fun i hi hr x hx y hy => ?_⟩
  have hu := (h i hi hr).trans (amplitude_antitone hν (cross hx hy).2)
  rw [← mul_pow]
  have hsq := pow_le_pow_left₀ (mul_pos hd (amplitude_pos hν _)).le hu 2
  refine hsq.trans ?_
  rw [amplitude, Real.sq_sqrt (Charge.axial_nonneg hν _)]
  exact hpos _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower
end
