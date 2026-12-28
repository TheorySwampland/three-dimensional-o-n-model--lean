module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere

/-!
# Passage from the flux estimates to the sphere

The only slot of the mixed kernel read here is the distinguished
insertion at zero. Positive-order plane estimates are needed only
through the integer part of the prediction exponent.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

variable {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {c : Part}
    {Δ R p : ℝ} {Z : Mixed} {J : Remote}

abbrev reading (G : ScalarStressKernel 2 (Fin 2)) (c : Part) : Sphere.Reading :=
  fun _ l => target G c l

theorem Ward.vanishes (h : Ward Δ R (reading G c) Z J) (hp : PointEstimate p Z) :
    Sphere.VanishesAbove G Δ p c :=
  fun k hk _ l _ hy => h.power_zero hp 0 k hk l hy

theorem Ward.estimates (h : Ward Δ R (reading G c) Z J) (hp : PointEstimate p Z)
    (h₀ : Sphere.PlaneBound K p 0 (reading G c))
    (hr : ∀ k : ℕ, 0 < k → (k:ℝ) ≤ p → Reflected K p Z k) :
    Sphere.Estimates K G Δ p c := by
  intro k
  by_cases hk : k = 0
  · subst k
    exact h₀
  rcases le_or_gt (k:ℝ) p with hkp|hkp
  · exact h.plane_bound (hr k (Nat.pos_of_ne_zero hk) hkp) 0
  refine ⟨1,1,one_pos,one_pos,?_⟩
  intro ρ hρ _ ι _ a w
  have he (i : ι) : power Δ 0 k (target G c (a i).label) (a i).point = 0 :=
    h.vanishes hp k hkp _ (plane_exterior hρ (a i)).1
  simp only [he, mul_zero, Finset.sum_const_zero, abs_zero]
  exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

open NonGaussian Scaling QFTInfra.Field.CorrelationFunction

theorem Ward.sphere_bound {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    (h : Ward Δ R (reading G c) Z J) (hp : PointEstimate p Z)
    (h₀ : Sphere.PlaneBound K p 0 (reading G c))
    (hr : ∀ k : ℕ, 0 < k → (k:ℝ) ≤ p → Reflected K p Z k)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hm : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Sphere.Analytic G c) :
    SphereBound (magneticExtension K) G Δ p c :=
  Sphere.sphereBound_of_conformal hν hS hm ha (h.vanishes hp) (h.estimates hp h₀ hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
