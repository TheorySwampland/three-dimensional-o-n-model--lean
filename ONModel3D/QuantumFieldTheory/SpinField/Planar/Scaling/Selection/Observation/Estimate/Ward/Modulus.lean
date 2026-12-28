module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Smooth

/-! # Stability of both Ward packets under short lattice averaging -/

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


variable {ν : Law} {D : Finset Site} {p : RealTest} {i : Separate.Test}
    {U V : Raw} {a s : Spacing} {q M r l : ℕ} {h C E B F E' : ℝ}
    {g : ℕ → ℝ} {b δ L K A J ξ σ γ t X : ℝ}

/-- The step modulus is taken after adding all tensor entries at the
same origin. The support used to measure it can vary with the mesh. -/
def ModulusBound (ν : Law) (p : RealTest) (i : Separate.Test) (h ξ σ : ℝ) : Prop :=
  ∃ K J : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop, ∃ D : Finset Site,
    Supported D (samples ν (spacing t) i.f) ∧
    Supported D (samples ν (spacing t) (fun _ : Fin 2 => Tail.truncate (scale ξ σ t) p)) ∧
    ∀ P ∈ probes ν (spacing t) D p i (scale ξ σ t) (width ξ σ t) h
      (horizon (spacing t) (error ξ t ^ σ)), ∀ j,
      Probe.modulus ν P (axisStep j) ≤ K * error ξ t ^ (-J) * terminal t

theorem CircuitBound.average {U : ℝ → Raw} (hw : CircuitBound ν U p i h ξ σ)
    (hν : IsFreeBoundaryState betaChi ν) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ)
    (hg : Construction.ReportScaleBound g b δ) (hδ : ξ < δ)
    (hL : 0 ≤ L)
    (hl : ∀ᶠ t in atTop, ∃ r B l F,
      Construction.Mesh.Local ν (U t) r B ∧
      Construction.Mesh.Local ν (smooth (radius g (terminal t)) (U t)) l F ∧
      B ≤ L * (length g (terminal t))⁻¹ ^ 3 * depth A (g (terminal t)) ^ X)
    (hm : ModulusBound ν p i h ξ σ) :
    CircuitBound ν (fun t => smooth (radius g (terminal t)) (U t)) p i h ξ σ := by
  obtain ⟨C,γ,hC,hγ,hc⟩ := hw
  obtain ⟨K,J,hK,hj⟩ := hm
  refine ⟨C + 3 * L * K,γ,by positivity,hγ,?_⟩
  filter_upwards [hc,hj,hl,eventually_ge_atTop (0:ℝ),width_bounds hξ hξ₁ hσ,
    tendsto_terminal.eventually (eventually_gt_atTop 0),tendsto_terminal.eventually hg.positive,
    depth_cost hg hδ A X J γ] with t hc hj hl ht hq hn hp he
  obtain ⟨D,hf,hg',hj⟩ := hj
  obtain ⟨r,B,l,F,hU,hV,hB⟩ := hl
  have hx := hc.transport hν hU hV hf hg' hq.1 fun P hP =>
    probe_cost hν hU hV ht (Nat.cast_pos.mpr hn) hp hL hK hB he P (hj P hP)
  simpa only [Circuits,one_mul,add_mul] using hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
