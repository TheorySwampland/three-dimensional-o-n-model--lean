module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Column
import Mathlib.Tactic.Linarith

/-! A drawing confined to the original half-cells has strictly separated exterior observations. The conclusion only needs the smaller radius of source atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Critical Network Network.Flow MeasureTheory Finset
open Acceleration.Support (Fiber Carrier)
open Scaling.Selection.Letter.Period.Magnetic.Placement (Layout)
open Network.Diagram (first last)
open Network.Mobius.Table (extent_le)
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {V : Finset Site} {ℓ : ℕ} {u r : ℝ}
    {O : Set (Point 2)}

theorem Outside.clear (ho : Outside V O) (hA : 4 ≤ F.protect) (w : Fiber F (1/2) 1 V) :
    Free.Clear F.ratio.val (Free.data w.val) O := by
  intro i y hy
  let j := owner (kinds w.val) (Network.Diagram.last i)
  obtain ⟨z,hz,hh⟩ := w.property.2.2 j
  rw [one_smul] at hh
  have hd := dist_triangle y (w.val.2 j).center (embed z)
  rw [dist_eq_norm y (embed z),dist_eq_norm _ (embed z)] at hd
  have he := (extent_le F.ratio.property (Free.data w.val) i).trans
    (size_le F.ratio_ge (fun _ => rfl) (Network.Diagram.last i))
  have hm : 4 * Network.Mobius.Table.extent F.ratio.val (Free.data w.val) i ≤
      F.protect * (w.val.2 j).last F.ratio.val :=
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans
      (mul_le_mul_of_nonneg_right hA ((w.val.2 j).last_pos F.ratio_ge).le)
  rw [← Diagram.center_last,Flow.center_draw]
  change _ ≤ dist y (w.val.2 j).center
  linarith only [hh,hd,hm,ho y hy z hz]

def source (F : Frame κ) (hr : 0 < r) (V : Finset Site) :=
  Acceleration.Start.layout F hr (le_refl (r/2)) V.equivFin.symm

abbrev Input (F : Frame κ) (r : ℝ) (V : Finset Site) :=
  Fin V.card → Fiber F (r/2) r {0}

def family (F : Frame κ) (hr : 0 < r) (V : Finset Site) (w : Input F r V) :=
  ((source F hr V).assemble w).val

def unitFamily (F : Frame κ) (ℓ : ℕ) (V : Finset Site) (w : Input F (Slot.scale F ℓ).val V) :=
  Slot.shrinkBy (Free.stretch F ℓ) (family F (Slot.scale F ℓ).property V w)

theorem unit_carrier (F : Frame κ) (ℓ : ℕ) (V : Finset Site) (w : Input F (Slot.scale F ℓ).val V) :
    Carrier F (1/2) 1 V (unitFamily F ℓ V w) := by
  have hw := (Free.rescale ((source F (Slot.scale F ℓ).property V).assemble w)).property
  have he : (Free.stretch F ℓ).val * ((Slot.scale F ℓ).val/2) = 1/2 := by
    rw [← mul_div_assoc,Free.stretch_mul]
  exact he ▸ hw

theorem unit_count (F : Frame κ) (ℓ : ℕ) (V : Finset Site) (w : Input F (Slot.scale F ℓ).val V) :
    Flow.count (unitFamily F ℓ V w).2 =
      Flow.count (family F (Slot.scale F ℓ).property V w).2 :=
  count_scale _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
