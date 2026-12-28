module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Sum

/-! # The summed physical response and the measured strain at the prescribed scale -/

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

open Equator.Peak.Wall (terminal)
open Speed (spacing error)
open Discrete.Cover (horizon)

variable {α κ ξ σ : ℝ}

def response (ν : Mesh.Grid.Law) (W : Mesh.Grid.Window) (H : Mesh.Grid.Marks) (k n : ℕ)
    (d h : ℝ) (z : Spacing → Spacing) (l : Fin m → Fin 2)
    (x : Fin m → Site) (M r : ℕ) (A : Stokes.Potential) :=
  (mesh n).val^3 * ∑ y ∈ active M r x,
    pairing ν (full ν W H k n h (Mesh.depth d h) A y) y (probe z n h l x)

theorem sample_eq (U : Mesh.Network) (g : ℕ → ℝ) (d : ℝ) (n : ℕ) :
    Mesh.sample U g d n = Mesh.sample U (fun _ => g n) d n := by
  unfold Mesh.sample Mesh.length
  rfl

theorem estimated (hν : IsFreeBoundaryState betaChi ν)
    (W : Mesh.Grid.Window) (H : Mesh.Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hp : Mesh.Parameters α κ) (hd : 0 ≤ d) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ) (m : ℕ) (p : ℝ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let u := error ξ t ^ σ
      let r := Contact.width ξ (2*σ) t
      let M := horizon (spacing t) u
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      let U := Mesh.sample (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) d n
      ∀ {x : Fin m → Site} {A : Stokes.Potential} {w : ℝ},
        0 ≤ w → Experiment n r M w u x A → ∀ l : Fin m → Fin 2,
          |response ν W H k n d h z l x M r A -
            (z (mesh n)).val^m * averaged ν U l x n h M A| ≤ error ξ t ^ p := by
  filter_upwards [Stokes.scale hp hd,Stokes.summed hν W H hk hp hd hξ hξ₁ hσ hδ
    (Stream.cost_pos m) m 13 p] with t hs ht
  intro n h u r M z U x A w hw e l
  unfold U
  rw [sample_eq]
  exact (error_bound hs hν W H hk z hw e l).trans (ht e.apart A e.bound l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial
end
