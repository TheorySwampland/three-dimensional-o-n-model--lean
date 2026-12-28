module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Double

/-! A bound for the actual standard cylinder from the bulk gain or the
positive-field test. The tested radii can have bounded multiplicative gaps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open MeasureTheory NonGaussian Threshold
open Current.Field (dose magnet)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B c C : ℝ} {J k : ℕ}

/-- With no hypothesis on the positive-field state, each tested pressure
radius gives an estimate at every cylinder of radius at least sixteen. -/
theorem standard_price {R s : ℕ} (hR : 16 ≤ R) (hs : 1 ≤ s) (hc : 0 < c)
    (hp : (s : ℝ) ^ 3 * pressure (c / s) ≤ C) :
    standardCurvature R ≤
      2 * 110592 / c ^ 2 * ((s : ℝ) / R) ^ 2 * standardCurvature (R / 8) +
        324 * C / c ^ 2 * ((R : ℝ) / s) :=
  price (by omega) hs hc (end_cost_le hR) hp (standard_estimate (by omega) _)

theorem bounded_of_sparse_pressure (hc : 0 < c) (hC : 0 < C) (hJ : 1 ≤ J)
    (hp : ∀ s : ℕ, k ≤ s → ∃ t : ℕ, 1 ≤ t ∧ t ≤ s ∧ s ≤ J * t ∧
      (t : ℝ) ^ 3 * pressure (c / t) ≤ C) : BoundedTwist :=
  bounded_of_pressure end_comparison
    (fun _ hR μ _ => standard_estimate (by omega) μ) hc hC hJ hp

theorem bounded_of_chemical (hc : 0 < c) (hC : 0 < C)
    (hp : ∀ s : ℕ, k ≤ s → (s : ℝ) ^ 3 * pressure (c / s) ≤ C) : BoundedTwist :=
  bounded_of_sparse_pressure (k := k+1) (J := 1) hc hC le_rfl fun s hs =>
    ⟨s, by omega, le_rfl, by simp, hp s (by omega)⟩

theorem bounded_of_sparse_test (hν : IsFreeBoundaryState betaChi ν)
    (hr : RowEstimate ν) (hp : PressureComparison) (hB : 0 < B) (hJ : 1 ≤ J)
    (ht : ∀ s : ℕ, k ≤ s → ∃ t : ℕ, 1 ≤ t ∧ t ≤ s ∧ s ≤ J * t ∧
      magnet (dose ν t) ≤ B * Real.sqrt (boxDensity ν t)) : BoundedTwist := by
  obtain ⟨l, _, c, C, hc, hC, hh⟩ := pressure_of_test hν hr hp hB
  refine bounded_of_sparse_pressure (k := max k (J*l)) hc hC hJ fun s hs => ?_
  obtain ⟨t,h₁,h₂,h₃,hm⟩ := ht s ((le_max_left ..).trans hs)
  exact ⟨t, h₁, h₂, h₃, hh t (Nat.le_of_mul_le_mul_left
    (((le_max_right ..).trans hs).trans h₃) hJ) hm⟩

theorem bounded_of_test (hν : IsFreeBoundaryState betaChi ν)
    (hr : RowEstimate ν) (hp : PressureComparison) (hB : 0 < B)
    (ht : ∀ s : ℕ, 1 ≤ s → magnet (dose ν s) ≤ B * Real.sqrt (boxDensity ν s)) :
    BoundedTwist := by
  obtain ⟨k,hk,c,C,hc,hC,hh⟩ := pressure_of_test hν hr hp hB
  exact bounded_of_chemical (k := k) hc hC fun s hs => hh s hs (ht s (hk.trans hs))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
