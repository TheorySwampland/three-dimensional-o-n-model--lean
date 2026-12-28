module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Net

/-! # Short averaging of the Gaussian sensor against the averaged probes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur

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


variable {ν : Discrete.Cover.Law} {D : Finset Site} {p : RealTest} {i : Separate.Test}
    {U V : Raw} {a s : Spacing} {q M r l : ℕ} {h C E B F E' : ℝ}
    {g : ℕ → ℝ} {b δ L K A J ξ σ γ t X : ℝ}

open Construction.Mesh (Parameters depth_one reportScale_le_one)
open Construction.Mesh.Grid

variable {k : ℕ} {α d : ℝ}

theorem CircuitBound.net (hν : IsFreeBoundaryState betaChi ν)
    (W : Window) (H : Marks) (hk : 4 ≤ (k : ℝ)) (hp : Parameters α d)
    (hA : 0 ≤ A) (hδ : ξ < 1 / 200 * (α / 20) * d)
    (hw : CircuitBound ν (fun t => Construction.Mesh.sample
      (Net.reading W ν H k) (reportScale α d) A (terminal t)) p i h ξ σ)
    (hm : ModulusBound ν p i h ξ σ) :
    CircuitBound ν (fun t => Discrete.Change.reading
      (Net.reading W ν H k) (reportScale α d) A (terminal t)) p i h ξ σ := by
  obtain ⟨C,γ,hC,hγ,hc⟩ := hw
  obtain ⟨K,J,hK,hj⟩ := hm
  have hL := Net.bound_pos W hk
  have hg := reportScale_bound hp.alpha hp.kappa
  refine ⟨C + 3 * Net.bound W k * K,γ,by positivity,hγ,?_⟩
  filter_upwards [hc,hj,eventually_ge_atTop (0:ℝ),
    tendsto_terminal.eventually (eventually_gt_atTop 0),
    tendsto_terminal.eventually (hp.length.eventually_ge_atTop 4),
    depth_cost hg hδ A 24 J γ] with t hc hj ht hn hℓ he
  obtain ⟨D,_,_,hu,hf,hg',hc⟩ := hc
  have hM := depth_one hA (reportScale_pos α d (terminal t)) (reportScale_le_one ..)
  have hU := Discrete.Change.sample_local hν W H hk hℓ hM (le_refl 102)
  have hV := (Discrete.Change.sample_translates hν W H hk hℓ hM (le_refl 102)).smooth_local
    hU (radius (reportScale α d) (terminal t))
  refine ⟨D,_,_,hV,hf,hg',fun P hP => ?_⟩
  have hb := probe_cost hν hU hV ht (Nat.cast_pos.mpr hn) (reportScale_pos ..)
    hL.le hK le_rfl he P (hj D hf hg' P hP)
  have hy := abs_add_le (Probe.evaluate hU P) (Probe.evaluate hV P - Probe.evaluate hU P)
  rw [add_sub_cancel] at hy
  have hc' := hc P hP
  rw [show Probe.evaluate hu P = Probe.evaluate hU P by rfl] at hc'
  exact hy.trans ((add_le_add hc' hb).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur
end
