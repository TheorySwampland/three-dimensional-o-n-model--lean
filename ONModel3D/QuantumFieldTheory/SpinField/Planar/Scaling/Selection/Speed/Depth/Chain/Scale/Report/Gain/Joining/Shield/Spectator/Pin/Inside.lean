module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Perimeter

/-! Use the exact strict aperture of the packed word throughout the common placement and its later refinements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin

open MeasureTheory Network Network.Flow Critical Finset Filter
open QFTInfra.Foundation (Point Config)
open Scaling.Selection.Letter.Period.Magnetic.Placement (Layout)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter.Restart (wide)
open Placed (Span Avoid)
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {u q v s : ℝ} {ℓ N n : ℕ}
    {O : Set (Point 2)} {V : Finset Site} {L : Layout F u v n}
local notation "a₀" => Recovery.Letter.Bump.mesh N

def tighten (L : Layout F u v n) (hq : q ≤ u) : Layout F q v n where
  center := L.center
  scale := L.scale
  small := L.small
  period := L.period
  inside i :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq (L.scale i).property.le)).trans (L.inside i)
  apart i j hij := (add_le_add (mul_le_mul_of_nonneg_left hq (L.scale i).property.le)
    (mul_le_mul_of_nonneg_left hq (L.scale j).property.le)).trans (L.apart i j hij)

theorem fits {m : ℕ} (g : Span F ℓ V N) (hu : u < 1/2) :
    Avoid (tighten g.layout (Precision.Chart.Child.packed_lt (F := F) (m := m) ℓ hu).le)
      (perimeter F N (Precision.Chart.Child.inside m u) V) := by
  intro z hz i
  change (Precision.Visit.dilation F ℓ N).val *
    ((Slot.scale F ℓ).val * Precision.Chart.Child.inside m u) + _ ≤ _
  rw [← mul_assoc,Precision.Visit.dilation_mul]
  exact hz _ (V.equivFin.symm i).property

theorem contained (g : Scaling.Selection.Letter.Period.Magnetic.Initial.Layout F u q)
    (ho : Contains V s O) (hl : Avoid L (perimeter F N s V)) :
    ∀ i, ∀ y : Point 2, ‖y‖ ≤ q →
      (wide N * L.scale i).val • y + (wide N).val • L.center i ∈ O := by
  intro i y hy
  change ((wide N).val * (L.scale i).val) • y + _ ∈ _
  rw [mul_smul,← smul_add]
  refine covered ho g.protect hl i ?_
  rw [add_sub_cancel_right,norm_smul_of_nonneg (L.scale i).property.le]
  have hq := (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans g.protect) g.pos.le)).trans
    g.room.le
  exact mul_le_mul_of_nonneg_left (hy.trans hq) (L.scale i).property.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin
end
