module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Gap
import Mathlib.Tactic.Linarith

/-! The private observation region is clear of every branch of the enlarged active graph after rescaling to unit cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Critical Reference MeasureTheory Network Network.Flow
open Experiment.Reading (groupedReader)
open Shield.Zoom (Watches)
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Precision.Chart.Child (inside inside_lt)
open Acceleration.Support (Fiber)
open Shield.Spectator.Placed (Outside)
open Shield.Spectator.Free (Clear data rescale stretch stretch_mul)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {V Y : Finset Site}
    {u u₁ r a : ℝ} {m ℓ : ℕ} {W : Reader A}

set_option maxHeartbeats 800000

open Shield.Frontier.Letter.Activation.Route.Cell (Moat moat margin_pos)
open Network.Flow.Mark.Tree (nodes)
open Network.Mobius.Table (extent_le)

local notation "r₀" => Subtype.val (Slot.scale F ℓ)
local notation "w₀" => Fiber F u₁ r₀ Y

theorem shield (hd : Disjoint V Y) (hg : u₁ + r₀ * Precision.Chart.Child.inside m u < r₀)
    (w : w₀) (i : ↥V) (x : Item) (hx : x ∈ nodes (rescale w).val) :
    Precision.Chart.Child.inside m u + F.protect * x.last F.ratio.val < ‖x.center - embed i.val‖ := by
  have h₀ : i.val ∉ Y := disjoint_left.mp hd i.property
  have hh := moat (v := Precision.Chart.Child.inside m u) one_pos (rescale w).property h₀ x hx
  rw [one_smul] at hh
  linarith only [hh,margin_pos (margin hg)]

theorem zone_clear (hd : Disjoint V Y) (hg : u₁ + r₀ * Precision.Chart.Child.inside m u < r₀)
    (hA : 4 ≤ F.protect) (w : w₀) :
    Clear F.ratio.val (data (Slot.shrinkBy (stretch F ℓ) w.val)) (zone m u V) := by
  change Clear F.ratio.val (data (rescale w).val) _
  intro i y hy
  let p := (rescale w).val
  let j := owner (kinds p) (Network.Diagram.last i)
  obtain ⟨z,hz,hh⟩ := (rescale w).property.2.2 j
  rw [one_smul] at hh
  have ht := dist_triangle y (p.2 j).center (embed z)
  rw [dist_eq_norm y (embed z),dist_eq_norm _ (embed z)] at ht
  have he := (extent_le F.ratio.property (data p) i).trans
    (size_le F.ratio_ge (fun _ => rfl) (Network.Diagram.last i))
  have hm : 4 * Network.Mobius.Table.extent F.ratio.val (data p) i ≤
      F.protect * (p.2 j).last F.ratio.val :=
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans
      (mul_le_mul_of_nonneg_right hA ((p.2 j).last_pos F.ratio_ge).le)
  rw [← Diagram.center_last,Flow.center_draw]
  change 4 * Network.Mobius.Table.extent F.ratio.val (data p) i ≤ dist y (p.2 j).center
  change ‖(p.2 j).center - embed z‖ + F.protect * (p.2 j).last F.ratio.val <
    (stretch F ℓ).val*u₁ at hh
  linarith only [hh,ht,hm,zone_far hd y hy z hz,margin hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
