module

public import QFTInfra.Foundation.Tube
public import QFTInfra.Foundation.TestFunction

/-!
# Wightman boundary values

At each order the analytic kernel on the forward tube has a tempered
boundary value. Polynomial growth in the real coordinates is uniform on
compact sets of imaginary parts.
[Analyticity and boundary values](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/verification/comparator/Definitions.lean#L145-L156).
-/

/-
Adapted from OSReconstruction, verification/comparator/Definitions.lean,
revision cf0904e34a7c146a9f312f601e3707dca4a87697.
Copyright (c) 2025 ModularPhysics Contributors. All rights reserved.
Released under Apache 2.0 license. The boundary limit also enters Wick pairing.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.Axiom.Wightman

open QFTInfra.Foundation QFTInfra.Foundation.Tube
open MeasureTheory Filter
open scoped Topology

/-- The complex point x + iεy used in boundary limits. -/
def approach {d n : ℕ} (x y : Config d n) (ε : ℝ) : ComplexConfig d n :=
  fun i μ => (x i μ : ℂ) + (ε : ℂ) * (y i μ : ℂ) * Complex.I

/-- The distributional limit from every interior direction of the tube. -/
def HasBoundaryValue {d n : ℕ} (F : ComplexConfig d n → ℂ) (w : Test d n → ℂ) : Prop :=
  ∀ (f : Test d n) (η : Config d n), ForwardDirection η →
    Tendsto (fun ε : ℝ => ∫ x : Config d n, F (approach x η ε) * f x)
      (𝓝[>] 0) (𝓝 (w f))

/-- A holomorphic kernel with polynomial growth in the real coordinates
uniformly on each compact set of admissible imaginary parts. -/
def ForwardAnalyticity {d : ℕ} (W : NPointFamily d) : Prop :=
  ∀ n, ∃ F : ComplexConfig d n → ℂ,
    DifferentiableOn ℂ F (forwardTube d n) ∧
    (∀ K : Set (Config d n), IsCompact K → K ⊆ {y | ForwardDirection y} →
      ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ x y : Config d n, y ∈ K →
        ‖F (approach x y 1)‖ ≤ C * (1 + ‖x‖) ^ N) ∧
    HasBoundaryValue F (W n)

end QFTInfra.Axiom.Wightman
end
