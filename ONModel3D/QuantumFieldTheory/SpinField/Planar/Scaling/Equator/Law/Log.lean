module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Log.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Log.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Power

/-! Strict relative growth on the lattice is equivalent to strict
dimension bounds for each fixed field. The forward implication uses
arbitrarily late samples and the converse uses a common negative step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open Critical MeasureTheory NonGaussian Orbit

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {m δ D : FieldLaw 2 → ℝ} {r : ℝ}

theorem strict_dimension_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (a : Axis (clusterLaws ν S p) (timeAct p) δ D r) :
    (∀ μ ∈ fixed (clusterLaws ν S p) (timeAct p),
      1 / 2 < dimension p μ ∧ dimension p μ < 3 / 4) ↔
    ∃ η L U : ℝ, 0 < η ∧ η ≤ 1 / 8 ∧ 0 < L ∧ 0 < U ∧
      ∀ n N : ℕ, 1 ≤ n → n ≤ N →
        L * ((N : ℝ) / n) ^ (3 / 2 + η) ≤ boxSum ν N / boxSum ν n ∧
        boxSum ν N / boxSum ν n ≤ U * ((N : ℝ) / n) ^ (2 - η) := by
  constructor
  · intro h
    obtain ⟨P, hP, Q, hQ, he, _⟩ := longPowers_interval hν hS hp hi hu a
    let η := min (1 / 8) (min (3 / 4 - dimension p P) (dimension p Q - 1 / 2))
    have hη : 0 < η := lt_min (by norm_num)
      (lt_min (sub_pos.mpr (h P hP).2) (sub_pos.mpr (h Q hQ).1))
    have hl : 3 / 2 + η < 3 - 2 * dimension p P := by
      have ht : η ≤ 3 / 4 - dimension p P := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [ht, hη]
    have hh : 3 - 2 * dimension p Q < 2 - η := by
      have ht : η ≤ dimension p Q - 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith only [ht, hη]
    obtain ⟨L, hL, h₁⟩ := Log.relative_lower hν hS hp hi hu a hl
      (fun μ hμ => by linarith only [(he μ hμ).2])
    obtain ⟨U, hU, h₂⟩ := Log.relative_upper hν hS hp hi hu a hh
      (fun μ hμ => by linarith only [(he μ hμ).1])
    exact ⟨η, L, U, hη, min_le_left _ _, hL, hU, fun n N hn hN =>
      ⟨h₁ n N hn hN, h₂ n N hn hN⟩⟩
  · rintro ⟨η, L, U, hη, _, hL, _, hb⟩ μ hμ
    obtain ⟨h₁, h₂⟩ := dimension_bounds hν hS hp hμ hL hb
    constructor <;> linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
