module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Average

/-! # Transfer of the signed estimates between sensors and support boxes -/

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

theorem Circuits.evaluate (hw : Circuits ν a U p i s q h M C E)
    (hν : IsFreeBoundaryState betaChi ν) (hU : Construction.Mesh.Local ν U r B)
    (hf : Supported D (samples ν a i.f))
    (hg : Supported D (samples ν a (fun _ : Fin 2 => Tail.truncate s p))) (hq : 0 < q) :
    |Probe.evaluate hU (mainProbe ν a D i h M)| ≤ 2 * a.val * (C * E) ∧
    |Probe.evaluate hU (referenceProbe ν a D s p q h M)| ≤ 2 * a.val * (C * E) := by
  obtain ⟨D',_,_,hU',hf',hg',h₁,h₂⟩ := hw
  constructor
  · rw [mainProbe,← Equator.Trace.Source.Local.aggregate_word hν hU hf]
    rw [mainProbe,← Equator.Trace.Source.Local.aggregate_word hν hU' hf'] at h₁
    exact h₁
  simp only [referenceProbe,pairProbe,map_sum,← pairProbe_term hν hU hg hq]
  simp only [referenceProbe,pairProbe,map_sum,← pairProbe_term hν hU' hg' hq] at h₂
  exact h₂

def probes (ν : Law) (a : Spacing) (D : Finset Site) (p : RealTest)
    (i : Separate.Test) (s : Spacing) (q : ℕ) (h : ℝ) (M : ℕ) : Set Probe :=
  {mainProbe ν a D i h M,referenceProbe ν a D s p q h M}

theorem Circuits.transport (hw : Circuits ν a U p i s q h M C E)
    (hν : IsFreeBoundaryState betaChi ν) (hU : Construction.Mesh.Local ν U r B)
    (hV : Construction.Mesh.Local ν V l F)
    (hf : Supported D (samples ν a i.f))
    (hg : Supported D (samples ν a (fun _ : Fin 2 => Tail.truncate s p))) (hq : 0 < q)
    (ht : ∀ P ∈ probes ν a D p i s q h M,
      |Probe.evaluate hV P - Probe.evaluate hU P| ≤ 2 * a.val * E') :
    Circuits ν a V p i s q h M 1 (C * E + E') := by
  obtain ⟨h₁,h₂⟩ := hw.evaluate hν hU hf hg hq
  have he (P : Probe) (hp : P ∈ probes ν a D p i s q h M)
      (hu : |Probe.evaluate hU P| ≤ 2 * a.val * (C * E)) :
      |Probe.evaluate hV P| ≤ 2 * a.val * (1 * (C * E + E')) := by
    rw [one_mul,mul_add]
    have hy := abs_add_le (Probe.evaluate hU P) (Probe.evaluate hV P - Probe.evaluate hU P)
    rw [add_sub_cancel] at hy
    exact hy.trans (add_le_add hu (ht _ hp))
  exact ⟨D,l,F,hV,hf,hg,he _ (Set.mem_insert ..) h₁,
    he _ (Set.mem_insert_of_mem _ rfl) h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
