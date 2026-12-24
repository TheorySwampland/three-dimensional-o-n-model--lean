module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Rotation

/-! The response to a homogeneous field at zero magnetization,
uniform-phase-diagram/ordering/bubble.md, equation (1). The exponents do not
depend on the number of components or on the sequence of finite quotients. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large

open Filter PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState fieldFactor)

variable {N : ℕ+} {β : ℝ}

theorem exists_magnetization_bound (hN : 3 ≤ N.val) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Covering) (e : Fin N) (h : ℝ), 0 < h → h ≤ 1 → ∀ᶠ n in atTop,
      magnetization (fieldState β (c.map n) e h) e ≤ C * h^(1/125:ℝ) :=
  Response.exists_level_bound hN hβ hz fun _ _ _ h1 h2 h3 =>
    Projection.projected hβ.le h1 h2 h3

theorem exists_pressure_bound (hN : 3 ≤ N.val) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Covering) (e : Fin N) (h : ℝ), 0 < h → h ≤ 1 → ∀ᶠ n in atTop,
      Real.log (fieldFactor β (c.map n) e h) ≤
        C * h^(126/125:ℝ) * Fintype.card (c.Cell n) :=
  Response.exists_factor_bound hN hβ hz fun _ _ _ h1 h2 h3 =>
    Projection.projected hβ.le h1 h2 h3

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large
