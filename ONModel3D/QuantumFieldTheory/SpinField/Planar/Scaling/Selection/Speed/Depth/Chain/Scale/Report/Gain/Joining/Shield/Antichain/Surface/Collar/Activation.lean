module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Collar.Disjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Collar.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.First
import Mathlib.Tactic.Linarith

/-! One geometric budget pays for all possible first encounters. The inverse cubic density uses the old cloud on the untouched complement and the inserted letter on each active region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Collar

open Metric
open QFTInfra.Foundation (Point radius)
open Network Network.Flow
open Letter.Period.Magnetic.Placement (Layout)
open Shield.Frontier.Letter.Activation.Route.Trace.Chart (double_length)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w : ℝ} {n : ℕ} (L : Layout F u w n)
    {i j : Fin n} (z : Space) {x y : Point 2} {p : Space}

set_option maxHeartbeats 900000


open Spherical.Mixed (Graph)
open Letter.Period.Magnetic
open Seed.Cap.Occupied.History (Cloud)

variable (hz : ‖z‖ = 1) {a : Cloud} {d : ℝ} {g : Graph}


open MeasureTheory
open Spherical.Projection.Registration.Patch (union)
open Acceleration.Start.Global.Chart (adaptive adaptive_contains adaptiveDensity activation_cost)
variable (hu : 0 ≤ u) (hv : u < v) (hv' : v ≤ 1/2) (hw : w ≤ 1)
    (hs : ∀ i j, i ≠ j → (L.scale i).val*v + (L.scale j).val*v ≤
      ‖L.center i-L.center j‖)
    (ha : ∀ i, a.Contains (chart z (L.center i)) ((L.scale i).val/16))
    (hF : 1 ≤ F.protect)

include hu hv hv' ha hF in
theorem outside_letter (hp : p ∉ patchAt L z v i)
    (Y : Slot.Local F u) (j : Fin (letterGraph L z hz i Y).word.1) :
    width u v * adaptive a d g p ≤ 2 * dist p ((letterGraph L z hz i Y).point j) := by
  have h₁ : 0 ≤ width u v := by unfold width; linarith only [hv]
  exact (mul_le_mul_of_nonneg_left (adaptive_contains (ha i) d g p) h₁).trans
    (patch_remote L z hu hv hv' hp (letter_support L z hz hF i Y j))

include hv hv' hw hs hF in
theorem active_density (hd : 0 < d) (Y : Fin n → Slot.Local F u) (A : Finset (Fin n)) :
    (∑ i ∈ A, ∫ y in patchAt L z v i,
        adaptiveDensity a d (union g (letterGraph L z hz i (Y i))) y ∂area) +
      (∫ y in (⋃ i ∈ A, patchAt L z v i)ᶜ, adaptiveDensity a d g y ∂area) ≤
      (d^3)⁻¹ * area.real Set.univ + 3*((Cloud.actual g).add a).cost d +
        ∑ i ∈ A, (16^3*outerCost + 3*(32^3 * gaps (Y i).val.2 2)) := by
  refine (activation_cost a hd g (fun i => letterGraph L z hz i (Y i)) (patchAt L z v)
    (fun i => chart z (L.center i)) (fun i => (L.scale i).val) (patch_measurable L z v)
    (patch_disjoint L z hw hv hs) (fun _ => chart_norm ..) (fun i => (L.scale i).property)
    (patch_subset L z hv.le hv') A).trans (add_le_add le_rfl (Finset.sum_le_sum ?_))
  intro i _
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (letter_gap L z hz hF hw i (Y i)) (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch.Collar
end
