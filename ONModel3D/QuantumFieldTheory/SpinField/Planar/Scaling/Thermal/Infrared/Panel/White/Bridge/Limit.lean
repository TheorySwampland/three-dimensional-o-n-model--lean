module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling.Finite

/-! The true-angle conditioning table at arbitrary nonnegative inverse temperature.
The background has no noisy columns, and both panels use the same probe unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Limit

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Scaling.Equator.Window
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open Equator.Window.Bridge (panel excess)
open UniqueCFT.Entropy (cmi)
open scoped Topology

variable {β X : ℝ} {L R : Ramp.Panel} {S Λ : Finset Site}

def empty : Ramp.Panel := ⟨∅,fun _ => 0⟩

theorem empty_subset (Λ : Finset Site) : empty.support ⊆ Λ := Finset.empty_subset _

theorem finite (hβ : 0 ≤ β) (hd : Disjoint L.support R.support)
    (hs : S ⊆ Λ) (l : L.support ⊆ Λ) (r : R.support ⊆ Λ) :
    excess (XY.freeLaw β Λ) X L.read (Ramp.truth S) R.read =
      (panel empty X (empty_subset Λ)).info (panel L X l) (panel R X r)
        (freeGraph hβ Λ) (observedSites Λ S) := by
  have h := (Equator.Window.Bridge.Layout.of_panel empty X (empty_subset Λ)).excess_eq
    (Equator.Window.Bridge.Layout.of_panel L X l) (Equator.Window.Bridge.Layout.of_panel R X r)
    XY.aligned hβ hs (Equator.Window.Bridge.tags_apart (Finset.disjoint_empty_left _))
      (Equator.Window.Bridge.tags_apart (Finset.disjoint_empty_left _))
      (Equator.Window.Bridge.tags_apart hd)
  rw [Equator.Window.Bridge.tags_read,Equator.Window.Bridge.tags_read,
    Ramp.White.labels,Equator.Window.Bridge.tags_read] at h
  rw [show Ramp.truth S ∪ empty.read = Ramp.truth S by simp [empty,Ramp.Panel.read]] at h
  exact h

theorem excess_tendsto (hβ : 0 ≤ β) (X : ℝ) (A B D : Finset Ramp.Label) :
    Tendsto (fun Λ : Finset Site => excess (XY.freeLaw β Λ) X A B D)
      atTop (𝓝 (excess (XY.freeState β) X A B D)) := by
  have hc (Z) := Equator.Window.Bridge.Stability.free_cost (A := Z) X hβ
    (Coupling.finite (XY.freeState_free hβ) X Z)
  exact (((hc (A ∪ B ∪ D)).add (hc B)).sub (hc (A ∪ B))).sub (hc (B ∪ D))

theorem tendsto (hβ : β ∈ Set.Icc (betaChi/2) betaChi) (_hX : 0 < X)
    (hd : Disjoint L.support R.support) (S : Finset Site) :
    Tendsto (fun Λ : Finset Site => excess (XY.freeLaw β Λ) X L.read (Ramp.truth S) R.read)
      atTop (𝓝 (cmi (Ramp.White.H (XY.freeState β) X) L.read (Ramp.truth S) R.read)) := by
  rw [Equator.Window.Bridge.cmi_excess _ _ (Ramp.read_disjoint hd)]
  exact excess_tendsto ((half_pos NonGaussian.Threshold.betaChi_pos).le.trans hβ.1) X _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Limit
end
