module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Result

/-! Power bounds at zero magnetization for every number of components at least
two, uniform-phase-diagram/ordering/bubble.md, equation (1), and
arm/thermal.md, equations (1) and (3). The constants are uniform on compact
sets of positive inverse temperatures. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large

open Filter PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState fieldFactor)

variable {N : ℕ+} {K : Set ℝ}

/-- The energy fluctuations per site in a homogeneous field on every finite quotient. -/
theorem exists_energy_variance (hN : 2 ≤ N.val) {r₀ : ℝ} (hr : 0 < r₀) (r₁ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : Type) [AddCommGroup T] [Fintype T] (p : Site →+ T),
      ∀ β ∈ Set.Icc r₀ r₁, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ e : Fin N,
        LeeYang.covariance (Response.tilt β p e h) (torusEnergy p) (torusEnergy p) ≤
          C * h ^ (-(2 / 3) : ℝ) * Fintype.card T :=
  Radial.exists_torus_variance hN (Lift.spin_bound Diagonal.circle_bound N) hr r₁

theorem energyVariance (hN : 2 ≤ N.val) (r₀ r₁ : ℝ) (hr : 0 < r₀) :
    Temperature.EnergyVariance N r₀ r₁ :=
  Radial.energy_variance_of_circle Diagonal.circle_bound hN r₀ r₁ hr

/-- The magnetization induced by a field at the temperatures of zero
spontaneous magnetization. -/
theorem exists_field_bound (hN : 2 ≤ N.val) (hK : IsCompact K) (hp : K ⊆ Set.Ioi 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ K, spontaneousMagnetization N β = 0 →
      ∀ (c : Covering) (e : Fin N) (h : ℝ), 0 < h → h ≤ 1 → ∀ᶠ n in atTop,
        magnetization (fieldState β (c.map n) e h) e ≤ C * h^(1/125:ℝ) :=
  Temperature.exists_level_bound hN (fun _ r₀ r₁ hr => energyVariance hN r₀ r₁ hr) hK hp

/-- The same bound for every cluster point of the periodic states in a fixed field. -/
theorem exists_cluster_bound (hN : 2 ≤ N.val) (hK : IsCompact K) (hp : K ⊆ Set.Ioi 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ K, spontaneousMagnetization N β = 0 →
      ∀ (c : Covering) (e : Fin N) (h : ℝ), 0 < h → h ≤ 1 →
        ∀ ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration N),
          MapClusterPt ν atTop (fun n => fieldState β (c.map n) e h) →
            magnetization ν e ≤ C * h^(1/125:ℝ) :=
  Temperature.exists_limit_bound hN (fun _ r₀ r₁ hr => energyVariance hN r₀ r₁ hr) hK hp

/-- The spontaneous magnetization near a temperature where it vanishes. The two
temperatures may occur in either order. -/
theorem exists_temperature_bound (hN : 2 ≤ N.val) (hK : IsCompact K) (hp : K ⊆ Set.Ioi 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ K, ∀ β' ∈ K, spontaneousMagnetization N β = 0 →
      spontaneousMagnetization N β' ≤ C * |β' - β|^(3/314:ℝ) :=
  Temperature.exists_temperature_bound hN (energyVariance hN) hK hp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large
