module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Chance

/-! The exceedance event is open on the observed plane. Its
probability is small under every fixed-rim core redraw. -/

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

open CenterPlane (observed measurable_observed)

def redraw (s : Set (SpinConfiguration 2)) (σ : SpinConfiguration 2) : ℝ :=
  ∫ x in (replace S σ) ⁻¹' s, root S (view S σ).1 x ^ 2 ∂prior (Core S)

def exceeds (F : Observable) (K : ℝ) : Set (SpinConfiguration 2) :=
  {σ | K * companion S F σ < F σ}

theorem exceeds_open (F : Observable) (K : ℝ) : IsOpen (exceeds S F K) :=
  isOpen_lt (continuous_const.mul (companion S F).continuous) F.continuous

theorem exceeds_measurable {F : Observable} (hf : DependsOn F (plane 0)) (K : ℝ) :
    MeasurableSet[observed 2 (plane 0)] (exceeds S F K) :=
  measurableSet_lt (measurable_const.mul
    (measurable_observed (companion S F).continuous.measurable (companion_on_plane S hf)))
    (measurable_observed F.continuous.measurable hf)

theorem rare (F : Observable) {K : ℝ} (hk : 0 < K) (σ : SpinConfiguration 2) :
    redraw S (exceeds S F K) σ ≤ (K^2)⁻¹ := by
  let f := radial S F (retain S σ)
  let g := root S (view S σ).1
  have he : (replace S σ) ⁻¹' exceeds S F K =
      {x | K * (‖lift f‖ * g x) < f x} := by
    ext x
    change K * companion S F (paste S (retain S σ,x)) < f x ↔ _
    rw [companion_paste]
    rfl
  rw [redraw,he]
  exact chance_bound f g (fun x => (root_pos S _ x).le) hk

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
