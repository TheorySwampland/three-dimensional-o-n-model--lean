module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Pair

/-!
# A magnetic word translated in the two-point chart

The response is linear in the first insertion. Its argument is the
vector before the fixed special conformal change of frame. This absorbs
the conjugation of each translation generator into the definition of the
response, so only the original flux translations appear in the Ward rule.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Construction Construction.ContactGrid
open Construction.Response (mesh)

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Directional Ward identity before choosing a particular word. -/
def Ward (A : Grading.Action W) (S : Finset Space) (F : Space → W →ₗ[ℝ] ℝ) : Prop :=
  ∀ t ∉ S, ∀ (i : Fin 3) (v : W),
    HasDerivAt (fun r : ℝ => F (t + r • basis i) v) (-F t (A.P i v)) 0

/-- The analytic inputs are local at each exceptional position. At infinity
only boundedness and one sequence of separated clusters are needed. -/
structure Chart (A : Grading.Action W) (w : W) where
  S : Finset Space
  origin : 0 ∉ S
  F : Space → W →ₗ[ℝ] ℝ
  cont : ∀ t ∉ S, ContinuousAt (fun u => F u w) t
  ward : Ward A S F
  small : ∀ a ∈ S, Tendsto (fun t => dist t a * |F t w|) (𝓝[≠] a) (𝓝 0)
  bounded : ∃ C R : ℝ, ∀ t, R ≤ ‖t‖ → |F t w| ≤ C
  q : ℝ
  cluster : ∃ u : ℕ → Space, Tendsto (fun n => ‖u n‖) atTop atTop ∧
    Tendsto (fun n => F (u n) w) atTop (𝓝 q)

/-- Read the lattice difference at the chart origin and the separated
magnetic product at its clustering limit. -/
def Pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    {n : ℕ → ℕ} (U V : PointSource n) (x : ℕ → Site) (y : Point 2) (c : ℝ)
    (A : Grading.Action W) (w : W) : Prop :=
  ∀ (m : ℕ) (l : Fin m → Fin 2) (ζ : Config 2 m), Function.Injective ζ →
    (∀ i, ζ i ≠ 0) → (∀ i, ζ i ≠ y) → ∀ ξ : ℕ → Fin m → Site,
    Tendsto (fun j => position (mesh (n j)) ∘ ξ j) atTop (𝓝 ζ) →
      ∃ H : Chart A w, Tendsto (fun j =>
        (∫ σ, U.X j σ * V.X j (QFTInfra.Lattice.MaximalCorrelation.translate (x j) σ) *
          spinWord z (mesh (n j)) l (ξ j) σ ∂ν.toMeasure) -
        c * ∫ σ, spinWord z (mesh (n j)) l (ξ j) σ ∂ν.toMeasure) atTop (𝓝 (H.F 0 w - H.q))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
