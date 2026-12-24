module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Test
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPolarization

/-! The properties of the limiting moments of a current and one transverse spin
component which determine their joint law. The observables form a commutative
algebra with a positive normalized functional. The current has a contact
coefficient `c` and the two-point coefficient `κ` on divergence-free tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (Normal)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

/-- Limiting moments of the joint field with the identities used below. -/
structure System (𝒜 : Type) [CommRing 𝒜] [Algebra ℝ 𝒜] (κ c m : ℝ) where
  mean : 𝒜 →ₗ[ℝ] ℝ
  field : Test →ₗ[ℝ] 𝒜
  mean_one : mean 1 = 1
  mean_sq_nonneg : ∀ a, 0 ≤ mean (a * a)
  /-- Moments of the current are controlled by the square norm of the test. -/
  current_bound : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ u : Fin 3 → RealTest, Compact u →
    mean (field (cur u) ^ (2*n)) ≤ C * dot u u ^ n
  /-- Moments of the spin gain two more half powers of the radius of the support. -/
  spin_bound : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (x : Point 2) (r M : ℝ), 0 < r → 0 ≤ M →
    ∀ f : RealTest, (∀ y, ‖f y‖ ≤ M) → (∀ y, r < ‖y - x‖ → f y = 0) →
      mean (field (spin f) ^ (2*n)) ≤ C * (r^5 * M^2)^n
  /-- Moments are continuous on all Schwartz tests. -/
  field_bound : ∀ (n : ℕ) (a : Option (Fin 3)), ∃ p : Seminorm ℝ RealTest, Continuous p ∧
    ∀ f, mean (field (Pi.single a f) ^ (2*n)) ≤ p f ^ (2*n)
  stationary : ∀ (x : Point 2) {n : ℕ} (s : Finset (Fin n)) (v : Fin n → Test),
    (∀ i, Compact (v i)) → mean (∏ i ∈ s, field (shift x (v i))) = mean (∏ i ∈ s, field (v i))
  mirror : ∀ (w : Normal) {n : ℕ} (s : Finset (Fin n)) (v : Fin n → Test),
    (∀ i, Compact (v i)) → mean (∏ i ∈ s, field (flip w (v i))) = mean (∏ i ∈ s, field (v i))
  positive : ∀ (w : Normal) (I : Type) [Fintype I] {n : ℕ} (a : I → ℝ)
    (s : I → Finset (Fin n)) (v : I → Fin n → Test), (∀ j i, Compact (v j i)) →
    (∀ j i b y, w.level y ≤ 0 → v j i b y = 0) →
      0 ≤ ∑ j, ∑ k, a j * a k *
        mean ((∏ i ∈ s j, field (v j i)) * ∏ i ∈ s k, field (flip w (v k i)))
  cluster : ∀ {n k : ℕ} (v : Fin n → Test) (w : Fin k → Test), (∀ i, Compact (v i)) →
    (∀ i, Compact (w i)) →
      Tendsto (fun x => mean ((∏ i, field (v i)) * ∏ j, field (shift x (w j))))
        (cocompact (Point 2)) (𝓝 (mean (∏ i, field (v i)) * mean (∏ j, field (w j))))
  ward : ∀ (g : RealTest), HasCompactSupport (⇑g) → ∀ {n : ℕ} (s : Finset (Fin n))
    (v : Fin n → Test), (∀ i, Compact (v i)) →
      mean (field (cur (grad g)) * ∏ i ∈ s, field (v i)) =
        ∑ i ∈ s, variation c m g (v i) * mean (∏ j ∈ s.erase i, field (v j))
  transverse : ∀ h u : Fin 3 → RealTest, Compact h → Compact u →
    mean (field (cur (curl h)) * field (cur u)) = κ * dot (curl h) u
  spin_mean : ∀ f : RealTest, HasCompactSupport (⇑f) → mean (field (spin f)) = 0
  spin_gaussian : ∀ f : RealTest, HasCompactSupport (⇑f) → ∀ n : ℕ,
    mean (field (spin f) ^ (n+2)) =
      (n+1 : ℝ) * mean (field (spin f) ^ 2) * mean (field (spin f) ^ n)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
