module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Seeded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Seed

/-! The tests on fixed layers remain nonnegative after taking the
energy-normalized limit of the inverse orbit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Window.End

open Critical Critical.Interaction Filter QFTInfra.Foundation QFTInfra.CFT
open Dose.Leg (Geometry)
open Dose.Neutral.Dipole (vacuum)
open Correlation (tick tick_unit)
open Uniqueness.Rank.Radial Angular
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d s : ℝ} {v : ℕ → Dose.Leg.Magnetic K Δ} {y : Dose.Leg.Magnetic K Δ}

private theorem wedge_nonneg (hy : Tendsto (fun j => (tick j)^d • v j) atTop (𝓝 y))
    {z : Copies K Δ} (hz : ∀ j, 0 ≤ ⟪Double.wedge (vacuum K Δ) (v j),z⟫_ℝ) :
    0 ≤ ⟪Double.wedge (vacuum K Δ) y,z⟫_ℝ := by
  have hw := Double.wedge_limit (tendsto_const_nhds (x := vacuum K Δ)) hy
  refine ge_of_tendsto (hw.inner (𝕜 := ℝ) tendsto_const_nhds) (Eventually.of_forall fun j => ?_)
  change 0 ≤ ⟪Double.bundle (vacuum K Δ) ((tick j)^d • v j),z⟫_ℝ
  rw [map_smul, Double.bundle_apply, real_inner_smul_left]
  exact mul_nonneg (Real.rpow_nonneg (tick_unit j).1.le _) (hz j)

theorem centered (hy : Tendsto (fun j => (tick j)^d • v j) atTop (𝓝 y))
    (hc : ∀ j, ⟪v j,vacuum K Δ⟫_ℝ = 0) : ⟪y,vacuum K Δ⟫_ℝ = 0 := by
  refine tendsto_nhds_unique (hy.inner (𝕜 := ℝ) (tendsto_const_nhds (x := vacuum K Δ)))
    (tendsto_const_nhds.congr fun j => ?_)
  rw [real_inner_smul_left,hc,mul_zero]

theorem positive (g : Geometry K Δ) (hv : ⟪vacuum K Δ,vacuum K Δ⟫_ℝ = 1)
    (hy : Tendsto (fun j => (tick j)^d • v j) atTop (𝓝 y)) (hc : ⟪y,vacuum K Δ⟫_ℝ = 0)
    (hr : ∀ j z, Initial.Root K Δ z → 0 ≤ ⟪Double.wedge (vacuum K Δ) (v j),z⟫_ℝ) :
    Wedge.Positive y :=
  (Initial.seeded g).positive hv hc ((Double.generates (Initial.roots K Δ)).test _
    (fun _ hz => wedge_nonneg hy (fun j => hr j _ hz)))

theorem angular_positive (p : Angular.Profile K Δ) (hu : Δ ≤ 3/4) {x : Dose.Leg.Magnetic K Δ}
    (hy : Tendsto (fun j => (tick j)^d • v j) atTop (𝓝 y))
    (hv : ∀ j, p.Positive hu s (v j) x) : p.Positive hu s y x :=
  fun W _ hκ hs t => wedge_nonneg hy (fun j => hv j W hκ hs t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Window.End
