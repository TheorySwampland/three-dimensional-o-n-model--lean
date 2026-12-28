module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Moment

/-!
# A single curvature estimate controls the real current in both laws
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics PhaseDiagram
open scoped InnerProductSpace

variable {Λ Ω : Finset Site} {S : Finset LatticeBond} {d : LatticeBond → ℝ} {C : ℝ}

open Construction

/-- The same zero-angle cost for every sufficiently large scale and each axial test. -/
def Uniform : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℕ in atTop, ∀ i : Fin 3,
    Pin (box (6*r-1)) (bonds r i) (direction r i) C

def Bounds (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop, ∀ i : Fin 3,
    (∫ σ, |gibbsAverage (box (6*r-1)) (J r i) σ|^4 ∂ν.toMeasure) ≤ D ∧
    prediction (J r i) (64*r) ≤ D

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ} {i : Fin 3}

theorem fourth (hν : IsFreeBoundaryState betaChi ν) (hc : 0 ≤ C)
    (h : Pin (box (6*r-1)) (bonds r i) (direction r i) C) :
    (∫ σ, |gibbsAverage (box (6*r-1)) (J r i) σ|^4 ∂ν.toMeasure) ≤
      24 * Real.exp (1/2) * C^2 := by
  rw [J_eq]
  simpa only [show 2*2 = 4 by rfl, show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num] using!
    h.even hc (bonds_incident r i) hν 2

theorem predict (hr : 0 < r) (hc : 0 ≤ C)
    (h : Pin (box (6*r-1)) (bonds r i) (direction r i) C) :
    prediction (J r i) (64*r) ≤ Real.sqrt C := by
  have hJ : IsBoundedObservable (J r i) := .of_continuous (J_continuous r i)
  refine (prediction_le_update (by positivity : 0 < 64*r) (by omega : 6*r ≤ 64*r) hJ).trans ?_
  rw [J_eq]
  exact h.first hc (bonds_incident r i) (freeCube_interior (by positivity) (by omega)) (exterior 0)

theorem Uniform.bounds (hu : Uniform) (hν : IsFreeBoundaryState betaChi ν) : Bounds ν := by
  obtain ⟨C, hc, hh⟩ := hu
  refine ⟨1 + 24 * Real.exp (1/2) * C^2 + Real.sqrt C, by positivity, ?_⟩
  filter_upwards [hh, eventually_gt_atTop 0] with r hr hp i
  constructor
  · exact (fourth hν hc (hr i)).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  · exact (predict hp hc (hr i)).trans (le_add_of_nonneg_left (by positivity))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
