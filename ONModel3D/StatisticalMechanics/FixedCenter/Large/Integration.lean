module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Bridge
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Projected
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Rotation

/-! The angle integration at zero magnetization,
uniform-phase-diagram/center/enlarge.md, lines 33–60. The exponent of the
cube side can be any number below 2/567. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large

open Filter PhaseDiagram Angle
open scoped Matrix

variable {N : ℕ+} {i j : Fin N} {β : ℝ}

theorem windowBound (hN : 12 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hij : i ≠ j) : WindowBound N β i j :=
  Window.windowBound_of_projected hN hβ hz hij fun _ _ _ h1 h2 h3 =>
    Projection.projected hβ.le h1 h2 h3

theorem exists_integration_bound (hN : 12 ≤ N.val) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) (h : i ≠ j) {p ε : ℝ} (A : Admissible p ε) :
    ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t, 0 < t → t ≤ t₀ →
      ∃ hd : 1 ≤ collar p ε t, collar p ε t ≤ width p t ∧
        (∀ v, v ⬝ᵥ (prediction N β h (width p t) (collar p ε t) hd *ᵥ v) ≤ β * (v ⬝ᵥ v)) ∧
        (prediction N β h (width p t) (collar p ε t) hd).trace ≤ C * (width p t * t ^ (-ε)) ∧
        ∀ (c : Covering) (r : ℕ) [NeZero r] (a : Site × Fin 3 → ℝ), (∀ e, |a e| ≤ 1) →
          Periodic r a → ∀ᶠ n in atTop,
            torusGain (N := N) β (c.map n) i j (fun e => t * descend (c.map n) a e) ≤
              t^2 / 2 * Fintype.card (c.Cell n) * (((r:ℝ)^3)⁻¹ * (∑ θ : Fin 3 → ZMod r,
                cubeForm N β h (width p t) (collar p ε t) hd a (lift r θ)) + C * t ^ (ε / 2)) :=
  torusGain_le (windowBound hN hβ hz h) (ratioPositive hβ.le h) h hβ hz A

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large
