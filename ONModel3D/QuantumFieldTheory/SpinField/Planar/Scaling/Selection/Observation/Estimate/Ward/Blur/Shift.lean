module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Modulus

/-! # One-cell modulus of the true word and reference probes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (Supported samples Probe blur blur_delta blur_sub blur_sum blur_eq)
open Discrete.Cover (Law Layout Plateau box_le horizon wordRadius pairRadius Sizes FixedRadius)
open Speed (spacing error)
open Discrete (Raw)
open Tail (points nodes pairWeight scale)
open Contact (width width_bounds)

variable {ν : Discrete.Cover.Law} {D : Finset Site} {p : RealTest} {i : Separate.Test}
    {n q m M r H : ℕ} {x : Fin n → Site} {a s : Spacing} {h ξ σ t : ℝ}

theorem modulus (hν : IsFreeBoundaryState betaChi ν)
    (p : RealTest) (hi : FixedRadius ν i h)
    (hh : 0 < h) (hu : h ≤ 1) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) :
    ModulusBound ν p i h ξ σ := by
  obtain ⟨K,hK,hb⟩ := Source.Local.modulus hν p i
  refine ⟨factor K,σ*19,by unfold factor; positivity,?_⟩
  filter_upwards [hi.layout p hξ hξ₁ hσ hh hu,eventually_room hξ hξ₁ hσ,
    width_bounds hξ hξ₁ hσ,eventually_ge_atTop (0:ℝ)] with t hl hr hq ht D _ _ P hP j
  let M := horizon (spacing t) (error ξ t ^ σ)
  have ha : 0 < (spacing t).val := (spacing t).property
  refine (hb (spacing t) D (scale ξ σ t) (width ξ σ t) h M (width ξ (3*σ) t)
    (3 * (spacing t).val * (M:ℝ)^2) (by positivity) ?_ ?_ P hP j).trans
      (volume hK ht hl.1 hr.2)
  · intro x hx k b d
    have hp := hl.2.1 x (Tail.mem_points.mpr hx)
    exact ⟨word_le (spacing t) hp k b d, fun _ hy =>
      potential_zero _ hp hr.1 k b d (fun hz => hy (box_le (Nat.sub_le ..) hz))⟩
  intro x hx b d
  have hp := hl.2.2 x (pair_mem hq.1 hx)
  exact ⟨joint_le hp hl.1.outer b d, fun _ hy =>
    joint_zero hp hl.1.outer hr.1 b d (fun hz => hy (box_le (Nat.sub_le ..) hz))⟩

open Equator.Peak.Wall (terminal)
open Construction (reportScale)
open Construction.Mesh (Parameters)
open Construction.Mesh.Grid

variable {k : ℕ} {α d A : ℝ}

theorem net (hν : IsFreeBoundaryState betaChi ν)
    (W : Window) (H : Marks) (hk : 4 ≤ (k : ℝ)) (hp : Parameters α d)
    (hA : 0 ≤ A) (hδ : ξ < 1 / 200 * (α / 20) * d)
    (hi : FixedRadius ν i h) (hh : 0 < h) (hu : h ≤ 1)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ)
    (hw : CircuitBound ν (fun t => Construction.Mesh.sample
      (Net.reading W ν H k) (reportScale α d) A (terminal t)) p i h ξ σ) :
    CircuitBound ν (fun t => Discrete.Change.reading
      (Net.reading W ν H k) (reportScale α d) A (terminal t)) p i h ξ σ :=
  CircuitBound.net hν W H hk hp hA hδ hw (modulus hν p hi hh hu hξ hξ₁ hσ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur
end
