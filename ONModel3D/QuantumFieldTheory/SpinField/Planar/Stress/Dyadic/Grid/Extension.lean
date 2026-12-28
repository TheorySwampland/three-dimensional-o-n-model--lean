module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.MagneticProbe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Monotone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Extension

/-! # One common control for original and appended reports -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open scoped Topology ContDiff
open QFTInfra.CFT NonGaussian


open Mesh Posterior

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {K : Set (Point 2)} {a₀ B₀ : ℝ}

theorem controlled_extend (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ) (hK : IsCompact K)
    (ha₀ : 0 < a₀) (hB₀ : 1 ≤ B₀) :
    ∃ a B : ℝ, 0 < a ∧ 1 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ c : ℝ, |c| ≤ t ^ 4 → ∀ x ∈ K, ∀ y ∈ K, ∀ (I : Type) (T : Grid.Table I),
      (∀ j, Controlled ν a₀ B₀ (T.signal j)) →
      (∀ i (u : Posterior.Axis) j, Controlled ν a₀ B₀ ((if u.1 = 0 then t else 1) • T.velocity i u j)) →
      let U := extend T z (mesh n) t c x y
      (∀ j, Controlled ν a B (U.signal j)) ∧
        (∀ i (u : Posterior.Axis) j, Controlled ν a B ((if u.1 = 0 then t else 1) • U.velocity i u j)) := by
  obtain ⟨a, B, ha, _, he⟩ := controlled hν hS hl hK
  have hmin : 0 < min a a₀ := lt_min ha ha₀
  have hmax : 1 ≤ max B B₀ := hB₀.trans (le_max_right _ _)
  refine ⟨min a a₀, max B B₀, hmin, hmax, ?_⟩
  filter_upwards [he] with n hn t ht ht' c hc x hx y hy I T hT hV
  have hp (i : Fin 2) : ![x,y] i ∈ K := by fin_cases i <;> assumption
  have hzero := controlled_zero ν (min a a₀) hmax
  have h₁ : |c| ≤ |t^4| := hc.trans (le_abs_self _)
  have h₂ : |t * c| ≤ |t^4| := by
    rw [abs_mul, abs_of_pos ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans h₁

  constructor
  · rintro ⟨i|i, j⟩
    · exact (hT (i,j)).weaken hmin.le (min_le_right _ _) (le_max_right _ _)
    simp only [extend, Sum.elim_inr]
    split
    · exact ((hn t ht ht' _ (hp i)).1.smul_le ha.le h₁).weaken
        hmin.le (min_le_left _ _) (le_max_left _ _)
    · exact hzero
  · rintro (i|i) u j
    · exact (hV i u j).weaken hmin.le (min_le_right _ _) (le_max_right _ _)
    simp only [extend, Sum.elim_inr]
    by_cases h : j = 0
    · rw [ite_eq_left h, moving]
      split
      · rw [smul_smul]
        exact (((hn t ht ht' _ (hp i)).2 u.2).smul_le ha.le h₂).weaken
          hmin.le (min_le_left _ _) (le_max_left _ _)
      · rw [smul_zero, smul_zero]
        exact hzero
    · rw [ite_eq_right h, smul_zero]
      exact hzero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
