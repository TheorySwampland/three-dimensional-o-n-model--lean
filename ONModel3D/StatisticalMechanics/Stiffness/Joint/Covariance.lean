module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Pair

/-! The covariance form of the joint field on current and spin tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair)
open QuantumFieldTheory.SpinField.Critical (RealTest)

/-- The current part of a joint test. -/
def currentPart (v : Test) : Fin 3 → RealTest := fun i => v (some i)

/-- The covariance of two joint tests. The gradient part of the current has the
contact coefficient `c`, the divergence-free part has `κ`, the spin has amplitude
`a`, and `m` is the mean of the spin turned by the generator. -/
def covariance (κ c m a : ℝ) (v w : Test) : ℝ :=
  κ * dot (currentPart v) (currentPart w) +
    (c - κ) * newtonPair (div (currentPart v)) (div (currentPart w)) -
    m * (newtonPair (div (currentPart v)) (w none) + newtonPair (div (currentPart w)) (v none)) +
    a * newtonPair (v none) (w none)

namespace System

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m a : ℝ} {S : System 𝒜 κ c m}

theorem pair_joint (hq : ∀ h, Compact h → ∀ f : RealTest, HasCompactSupport (⇑f) →
      S.mean (S.field (cur (curl h)) * S.field (spin f)) = 0)
    (ha : ∀ f g : RealTest, HasCompactSupport (⇑f) → HasCompactSupport (⇑g) →
      S.mean (S.field (spin f) * S.field (spin g)) = a * newtonPair f g) {v w : Test}
    (hv : Compact v) (hw : Compact w) :
    S.mean (S.field v * S.field w) = covariance κ c m a v w := by
  have h (v : Test) : S.field v = S.field (cur (currentPart v)) + S.field (spin (v none)) := by
    rw [← map_add]
    exact congrArg S.field (eq_cur_add_spin v)
  have h1 := pair_current (S := S) (u := currentPart v) (w := currentPart w)
    (fun i => hv (some i)) fun i => hw (some i)
  have h2 := pair_spin (u := currentPart v) hq (fun i => hv (some i)) (hw none)
  have h3 := pair_spin (u := currentPart w) hq (fun i => hw (some i)) (hv none)
  have h4 := ha _ _ (hv none) (hw none)
  rw [h v, h w, add_mul, mul_add, mul_add, map_add, map_add, map_add,
    mul_comm (S.field (spin (v none))) (S.field (cur _))]
  rw [h1, h2, h3, h4, covariance]
  ring

end System

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
