module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Modulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Net

/-! # Averaging the actual local Gaussian report network -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace.Source.Local (Supported samples Probe)
open Discrete.Cover (Law horizon wordRadius)
open Speed (spacing error)
open Discrete (Raw)
open Tail (points nodes pairWeight scale)
open Contact (width width_bounds)
open Equator.Peak.Wall (terminal tendsto_terminal)
open Construction (reportScale reportScale_bound reportScale_pos reportRadius)
open Construction.Mesh (depth length sample)
open Discrete.Change (smooth radius reading)


variable {ν : Discrete.Cover.Law} {p : RealTest} {i : Separate.Test} {h A ξ σ : ℝ}

open Construction.Mesh (Parameters depth_one reportScale_le_one)
open Construction.Mesh.Grid

variable {k : ℕ} {α d : ℝ}

theorem CircuitBound.net (hν : IsFreeBoundaryState betaChi ν)
    (W : Window) (H : Marks) (hk : 4 ≤ (k : ℝ)) (hp : Parameters α d)
    (hA : 0 ≤ A) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ)
    (hδ : ξ < 1 / 200 * (α / 20) * d)
    (hw : CircuitBound ν (fun t => Construction.Mesh.sample
      (Net.reading W ν H k) (reportScale α d) A (terminal t)) p i h ξ σ)
    (hm : ModulusBound ν p i h ξ σ) :
    CircuitBound ν (fun t => Discrete.Change.reading
      (Net.reading W ν H k) (reportScale α d) A (terminal t)) p i h ξ σ := by
  refine hw.average (X := 24) (A := A) hν hξ hξ₁ hσ
    (reportScale_bound hp.alpha hp.kappa) hδ (Net.bound_pos W hk).le ?_ hm
  filter_upwards [tendsto_terminal.eventually (hp.length.eventually_ge_atTop 4)] with t hℓ
  have hM := depth_one hA (reportScale_pos α d (terminal t)) (reportScale_le_one ..)
  have hU := Discrete.Change.sample_local hν W H hk hℓ hM (le_refl 102)
  have hV := (Discrete.Change.sample_translates hν W H hk hℓ hM (le_refl 102)).smooth_local
    hU (radius (reportScale α d) (terminal t))
  exact ⟨_,_,_,_,hU,hV,le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
