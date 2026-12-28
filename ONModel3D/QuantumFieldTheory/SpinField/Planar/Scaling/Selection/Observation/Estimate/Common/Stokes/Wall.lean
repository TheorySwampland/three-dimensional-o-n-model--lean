module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Cut

/-! A separated magnetic spectator may have any number of legs.
Only the root is truncated, and both its prediction and the actual
pairing converge under truncation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction Filter MeasureTheory
open Thermal.Dose.Transport (magnet)
open QFTInfra.LatticeMaximalCorrelation renaming shift → move
open scoped Topology

variable {ν : Mesh.Grid.Law} {n : ℕ} {X : Observable}

private theorem tendsto_moment (hν : IsFreeBoundaryState betaChi ν)
    (hm : Measurable X) (hi : Integrable X ν.toMeasure)
    (l : Fin n → Fin 2) (x : Fin n → Site) (a : Site) :
    Tendsto (fun j => moment ν l x (orbitCut X j) a) atTop (𝓝 (moment ν l x X a)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun σ => |move a X σ * ∏ i, (σ (x i)).val (l i)|) ?_
    (moment_integrable l x hν hi a).abs ?_ ?_
  · exact fun j => (moment_integrable l x hν ((orbitCut_bounded hm j).integrable ν)
      a).aestronglyMeasurable
  · intro j
    filter_upwards with σ
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (orbitCut_bound _ _ _).1 (abs_nonneg _)
  · filter_upwards with σ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [orbitCut_eventually X (QFTInfra.LatticeMaximalCorrelation.translate a σ)]
      with j hj
    exact congrArg (· * _) hj.symm

theorem separated (hν : IsFreeBoundaryState betaChi ν) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧
      ∀ {L n : ℕ} {x : Fin n → Site} {a : Site} {X : Observable},
      2 ≤ L → (∀ i j, i ≠ j → 20*(L:ℝ) < ‖x i - x j‖) →
      (∀ i, 20*(L:ℝ) < ‖a - x i‖) → Measurable X → Integrable X ν.toMeasure →
      DependsOn X (box L : Set Site) → ∀ l : Fin n → Fin 2,
        |moment ν l x X a| ≤ A * prediction X L * (D * magnet ν L)^n := by
  obtain ⟨A,D,hA,hD,hm⟩ := middle hν
  refine ⟨A,D,hA,hD,?_⟩
  intro L n x a X hL hx hy hX hi hs l
  exact le_of_tendsto_of_tendsto (tendsto_moment hν hX hi l x a).abs
    (((Shell.tendsto_prediction_cut hν hX hi hs (by omega : 0 < L) le_rfl).const_mul A).mul_const _)
    (Eventually.of_forall fun j => hm hL le_rfl hx hy (orbitCut_bounded hX j)
      (orbitCut_dependsOn hs j) l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
