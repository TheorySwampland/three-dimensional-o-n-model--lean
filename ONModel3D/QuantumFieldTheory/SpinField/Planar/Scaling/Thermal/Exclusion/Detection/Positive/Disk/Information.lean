module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Redrawn

/-! Uniform conditional information on the observed zero plane
yields the required open-event comparison for all redraws. -/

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
open CenterPlane (observed observed_le)

/-- Relative entropy of the true plane law with respect to the
conditional product formed by retaining the rim and redrawing the
interior. Off-plane spins are not tested. -/
def information : ℝ≥0∞ :=
  InformationTheory.klDiv (vacuum.trim (observed_le 2 (plane 0)))
    ((redrawn S).trim (observed_le 2 (plane 0)))

theorem redrawn_le {s : Set (SpinConfiguration 2)} (hs : MeasurableSet s)
    {δ : ℝ} (hd : 0 ≤ δ) (he : ∀ σ, redraw S s σ ≤ δ) :
    (redrawn S).real s ≤ δ := by
  have hn : 0 ≤ ∫ σ, redraw S s σ ∂vacuum :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  rw [measureReal_def,redrawn_apply S hs,ENNReal.toReal_ofReal hn]
  by_cases hi : Integrable (redraw S s) vacuum
  · exact (integral_mono hi (integrable_const δ) he).trans_eq (by simp)
  rw [integral_undef hi]
  exact hd

theorem probability_comparison {C ε : ℝ} (hc : information S ≤ ENNReal.ofReal C)
    (hC : 0 ≤ C) (he : 0 < ε) :
    Compares S (Real.exp (-((C+1)/ε))) ε := by
  intro s hs hm hr
  unfold information at hc
  have ha := @event_rare _ (observed 2 (plane 0)) _ _ _ _ C ε hC he hc s
  simp only [measureReal_def,trim_measurableSet_eq _ hm] at ha
  exact ha (redrawn_le S hs.measurableSet (Real.exp_pos _).le hr)

variable {ι : Type*} {u : Ultrafilter ι} {d : ι → ℕ} {V : ∀ i, Mask (d i)}

theorem resampling_of_information {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ᶠ i in u, information (V i) ≤ ENNReal.ofReal C) :
    Resampling u V := by
  intro ε he
  exact ⟨_,Real.exp_pos _,hi.mono fun i h => probability_comparison (V i) h hC he⟩

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
