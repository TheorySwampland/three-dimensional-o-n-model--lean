module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Definition

/-! The statements used by arrival/radial.md from summable/laplacian.md,
reconnect/flux.md, reconnect/prefix.md and from summable/window.md. The two
averaging statements are given for arbitrary slowly varying weights. The
sharp truncation `P n i = 1` for `i ≤ n` gives the unweighted pages, the
weights `ρ ^ |i-j|` with `ρ → 1` give the relative costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial

open Filter MeasureTheory
open Infrared (step)
open scoped Topology

variable {N : ℕ+}

/-- Pointwise bounds away from the origin, summable/laplacian.md (2), (3) and
the reflection Cauchy inequality across the middle plane. -/
structure Kernel (G : Site → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ G x
  zero_pos : 0 < G 0
  mirror : ∀ x, G (Function.update x 0 (-x 0)) = G x
  axial : Antitone fun t : ℕ => G (axis t)
  axial_pos : ∀ t : ℕ, 0 < G (axis t)
  dominated : ∀ x, G x ≤ G (axis (rad x))
  infrared : ∃ C, ∀ x, G x ≤ C / (1 + rad x)
  slope : ∃ C, ∀ x k, 8 ≤ rad x → |G (x + step k) - G x| ≤ C / rad x * G (axis (rad x / 2))
  curve : ∃ C, ∀ x k m, 8 ≤ rad x →
    |G (x + step k + step m) - G (x + step k) - G (x + step m) + G x| ≤
      C / (rad x : ℝ)^2 * G (axis (rad x / 2))
  inserted_nonneg : ∀ t : ℕ, 3 ≤ t → 0 ≤ lap (lap G) (axis t)
  inserted_axial : ∀ s t : ℕ, 3 ≤ s → s ≤ t → lap (lap G) (axis t) ≤ lap (lap G) (axis s)
  inserted_bound : ∃ C, ∀ t : ℕ, 3 ≤ t → lap (lap G) (axis t) ≤ C / (t:ℝ)^5
  inserted_dominated : ∀ x, 3 ≤ rad x → |lap (lap G) x| ≤ lap (lap G) (axis (rad x))
  cross : ∀ x, 4 ≤ rad x →
    lap G x ^ 2 ≤ lap (lap G) (axis (rad x - 1)) * G (axis (rad x - 1))

/-- The transverse flux, reconnect/prefix.md (7) for the single field. -/
structure Flux (G : Site → ℝ) : Prop where
  summable : ∀ j : ℕ, Summable fun y : ℤ × ℤ => G (slice (2^j) y) - G (slice (2^(j+1)) y)
  nonneg : ∀ j, 0 ≤ flux G j
  antitone : Antitone (flux G)

/-- The averaging argument of summable/laplacian.md for slowly varying weights:
the second moment is coercive on the energy. -/
def Coercive (G : Site → ℝ) : Prop :=
  ∀ P : ℕ → ℕ → ℝ, (∀ n i, 0 ≤ P n i) →
    (∀ n, Summable (P n)) → (∀ n, 0 < ∑' i, P n i * excess G i) →
    (∀ m : ℕ, Tendsto (fun n => (∑' i, |P n (i+1) - P n i| * excess G (i-m)) /
      ∑' i, P n i * excess G i) atTop (𝓝 0)) →
    Tendsto (fun n => (∑' i, P n i / 4^i) / ∑' i, P n i * excess G i) atTop (𝓝 0) →
    ∃ δ > 0, ∀ᶠ n in atTop,
      δ * (∑' i, P n i * excess G i) ≤ ∑' i, P n i * (moment G (i+1) - moment G i)

/-- The contradiction of summable/window.md for slowly varying weights and
amplitudes: the energy cannot be negligible against the deficits. -/
def Rigid (i : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (G : Site → ℝ) : Prop :=
  ∀ P A : ℕ → ℕ → ℝ, (∀ n k, 0 ≤ P n k) → (∀ n k, 0 < A n k) →
    (∀ n, Summable (P n)) → (∀ n, Summable fun k => P n k / A n k * deficit i ν k) →
    (∃ C, ∀ n k, A n (k+1) ≤ C * A n k ∧ A n k ≤ C * A n (k+1)) →
    (∃ C, ∀ n k, ∑ x ∈ box (2^k), G x ≤ C * 4^k * A n k) →
    (∀ n, 0 < ∑' k, P n k / A n k * deficit i ν k) →
    (∀ m : ℕ, Tendsto (fun n => (∑' k, |P n (k+1) / A n (k+1) - P n k / A n k| *
      deficit i ν (k+m)) / ∑' k, P n k / A n k * deficit i ν k) atTop (𝓝 0)) →
    (∀ m : ℕ, Tendsto (fun n => (∑' k, P n k * excess G (k-m)) /
      ∑' k, P n k / A n k * deficit i ν k) atTop (𝓝 0)) → False

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial
end
