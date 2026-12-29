module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Residual

/-! Uniform cancellation of finite time filters against any supported exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Filter MeasureTheory Set
open UniqueCFT.Entropy
open Light.Plane (step Whole)
open Light.Frequency (displacedSample)
open NonGaussian (betaChi)
open scoped Topology

/-- The heat depth is uniform over all bounded rectangular readings and
all separated exterior readings at a given cancellation stride. -/
def FilterEstimate {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) : Prop :=
  ∀ (a b : ℂ) (δ : ℝ), 0 < δ → ∀ H : ℕ, 0 < H →
    ∃ s : ℕ, 0 < s ∧ ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ K : ℝ, 0 < K →
      ∀ᶠ r : ℝ in atTop, ∀ m L : ℕ, κ*r/2 ≤ (m : ℝ) → (m : ℝ) ≤ κ*r →
        ⌊r*(s : ℝ)⌋₊ ≤ L →
        ∀ B E : Finset Sweep.Site, Inside a b r B → Outside a b δ r E →
          ∀ T S, Light.Edge.Fixed hν B K T → Light.Edge.Fixed hν E K S →
            ∀ p : (ℤ → ℂ) →ₗ[ℂ] ℂ, Light.Slab.Cancellation m H p → ∀ x y : Whole ν,
              ‖p (displacedSample (step hν) T S x y L)‖ ≤
                ‖x‖ * (K*K*Real.exp (-(m : ℝ)) * ‖y‖)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
