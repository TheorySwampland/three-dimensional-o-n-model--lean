module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Probe.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Kernel.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Velocity

/-! The moving observation has the cost of its centered finite difference
at every prescribed power of the report error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Stress Stress.Fixed.Construction QFTInfra.Foundation
open Equator.Trace.Source.Local.Report
open OrderedPhase.Wick (axisDerivative)
open Discrete.Common.Stokes (windowBox kernel grid)
open Response (mesh mesh_val)
open Construction.Displacement renaming step → axisStep

variable {ν : Mesh.Grid.Law} {n m : ℕ} {h : ℝ}

open Discrete.Common
open Discrete.Common.Stokes (factor probe pairing linearArray full)
open Ward.Stream (active reading Experiment)

variable {M r k : ℕ} {w d u : ℝ} {x : Fin m → Site} {A : Stokes.Potential}

open Thermal.Dose.Transport (magnet magnet_pos)
open Gap.Compact (ApartAt ProductControl)
open Discrete.Cover.Increment (grid_distance)

variable {A₀ B C K Z E : ℝ} {L R : ℕ}

open Equator.Peak.Wall (terminal)
open Speed (spacing error)
open Discrete.Cover (horizon)
open Discrete.Cover.Increment (velocity_cost strain_cost kernel_cost eventually_grid)
open Discrete.Common.Stokes (predictionRadius)

variable {α κ ξ σ : ℝ}

theorem probe_estimated (hν : IsFreeBoundaryState betaChi ν)
    (hp : Mesh.Parameters α κ) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ) (hm : 0 < m) (p : ℝ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let u := error ξ t ^ σ
      let r := Contact.width ξ (2*σ) t
      let M := horizon (spacing t) u
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {x : Fin m → Site} {A : Stokes.Potential} {w : ℝ},
        Experiment n r M w u x A → ∀ l : Fin m → Fin 2,
          let y := Detector.point (mesh n) ∘ x
          |External.Shell.drift ν z n h y y l -
            (z (mesh n)).val^m * drift ν l x n h| ≤ error ξ t ^ p := by
  obtain ⟨C,hC,he⟩ := moving_cost
  exact probe_estimated_of ⟨C,hC,fun n hn h hh hℓ =>
    he n hn h hh ((by norm_num : (1:ℝ) ≤ 4).trans hℓ)⟩
    (fun z l x hn hh hℓ hδ hK hE hD hx hk hv hd =>
      velocity z l x hn hh hℓ hδ hK hE hD hx hk hv hd)
    hν hp hξ hξ₁ hσ hδ hm p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial
end
