module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Exhaust

/-! It suffices to bound the relative entropy of arbitrarily
large finite square observations, with no loss in the event bound. -/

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

open CenterPlane (observed)
open scoped ENNReal

def cost (n : ℕ) : ℝ≥0∞ :=
  InformationTheory.klDiv (vacuum.map (coord n)) ((redrawn S).map (coord n))

theorem read_window {n : ℕ} {s : Set Angle} (hm : MeasurableSet[observed 2 (window n)] s) :
    ∃ D : Set (Config (Patch n)), MeasurableSet D ∧ coord n ⁻¹' D = s := by
  let τ := Classical.choice (nonempty_of_isProbabilityMeasure vacuum)
  let F := fillRegion (square n) τ
  refine ⟨F ⁻¹' s,hm.1.preimage (continuous_fill _ _).measurable,Set.ext fun σ => ?_⟩
  refine hm.2 (F (coord n σ)) σ fun i hi => ?_
  have hs : i ∈ square n := Finset.mem_filter.mpr ⟨hi.2,hi.1⟩
  rw [show F = fillRegion (square n) τ from rfl,fillRegion,dite_eq_left hs]
  rfl

theorem finite_comparison {C ε : ℝ} (hC : 0 ≤ C) (he : 0 < ε)
    (hc : ∀ᶠ n in atTop, cost S n ≤ ENNReal.ofReal C) :
    Compares S (Real.exp (-((C+1)/ε))) ε := by
  intro s hs hm hr
  have hd := redrawn_le S hs.measurableSet (Real.exp_pos _).le hr
  refine le_of_tendsto (cylinder_limit hs hm) ?_
  filter_upwards [hc] with n hn
  obtain ⟨D,hD,hf⟩ := read_window (cylinder_observed hs n)
  unfold cost at hn
  have ha := event_rare hC he hn (s := D)
  rw [measureReal_def,measureReal_def,Measure.map_apply (coord n).continuous.measurable hD,
    Measure.map_apply (coord n).continuous.measurable hD,hf] at ha
  exact ha ((measureReal_mono (cylinder_subset s n)).trans hd)

variable {ι : Type*} {u : Ultrafilter ι} {d : ι → ℕ} {V : ∀ i, Mask (d i)}

theorem resampling_of_cost {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ᶠ i in u, ∀ᶠ n in atTop, cost (V i) n ≤ ENNReal.ofReal C) :
    Resampling u V := by
  intro ε he
  exact ⟨_,Real.exp_pos _,hi.mono fun i h => finite_comparison (V i) hC he h⟩

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
