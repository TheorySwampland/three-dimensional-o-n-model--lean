module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Charge
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! Conditional information increases with the observed square.
A uniform bound on cofinal finite windows therefore controls every
open-event comparison on the full plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open Split (Mask Core Base Outer separate paste radial density rim trial readings)

variable (S : Mask h)

open scoped ENNReal
open InformationTheory

theorem cost_mono : Monotone (cost S) := by
  intro m n hmn
  have hm := (small hmn).continuous.measurable
  have hn := (coord n).continuous.measurable
  have he : small hmn ∘ coord n = coord m := funext fun σ => small_coord hmn σ
  have h := klDiv_map_le (vacuum.map (coord n)) ((redrawn S).map (coord n)) hm
  rw [Measure.map_map hm hn,Measure.map_map hm hn,he] at h
  exact h

/-- A cofinal supply of bounded larger windows suffices. -/
def Buffered (C : ℝ) : Prop :=
  ∀ m : ℕ, ∃ n ≥ m, ∃ hn : h ≤ n, conditionalCost S hn ≤ C

theorem Buffered.bound {S : Mask h} {C : ℝ} (hb : Buffered S C) (m : ℕ) :
    cost S m ≤ ENNReal.ofReal C := by
  obtain ⟨n,hm,hn,hc⟩ := hb m
  exact (cost_mono S hm).trans ((cost_eq S hn).le.trans (ENNReal.ofReal_le_ofReal hc))

variable {ι : Type*} {u : Ultrafilter ι} {d : ι → ℕ} {V : ∀ i, Mask (d i)}

theorem resampling_of_buffer {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ᶠ i in u, Buffered (V i) C) :
    Resampling u V :=
  resampling_of_cost hC (hi.mono fun _ h => .of_forall h.bound)

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
