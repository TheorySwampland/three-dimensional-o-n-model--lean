module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Translation

/-! The enlarged observation box lies inside the prediction radius.
The product estimate therefore holds uniformly in every slot of the translated word. -/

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

theorem wide_moment (hp : Leg.Prices ν L B) (ha : 0 < A₀) (hc : ProductControl ν A₀)
    (hx : ∀ i j, i ≠ j → 24*(L:ℝ) ≤ ‖x i-x j‖)
    (hr : ⌈8*((n:ℝ)*h)⌉₊ + 1 + 1 ≤ L) (l : Fin m → Fin 2)
    (v : Fin m → Site) (hv : ∀ i, v i ∈ wide n h) :
    |spinMoment ν l (x+v)| ≤ (A₀*(B*magnet ν L))^m :=
  hp.magnetic ha hc (grid_distance (Nat.le_of_succ_le hr) hx hv hp.large) l

theorem probe_price (m M n : ℕ) (h C K A₀ B Z F : ℝ) (hh : 0 < h) :
    m * 3 * ((mesh n).val * M) * Z ^ m * (C / ((n:ℝ)*h^2)) * K^(m-1) * (A₀*(B*F))^m =
      ((m:ℝ)*3*C*K^(m-1)*(A₀*B)^m) * (Z*F)^m *
        ((mesh n).val*M*((n:ℝ)⁻¹*h^(-2:ℝ))) := by
  rw [Real.rpow_neg hh.le,Real.rpow_two,mul_pow Z F,← mul_assoc A₀ B F,mul_pow (A₀*B) F]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial
end
