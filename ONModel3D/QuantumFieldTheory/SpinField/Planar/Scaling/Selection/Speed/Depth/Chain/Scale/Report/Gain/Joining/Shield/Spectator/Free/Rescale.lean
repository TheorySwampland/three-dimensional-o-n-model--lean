module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Alphabet

/-! Pass from the charged radius of a word to unit-spaced physical coordinates. This keeps its marks, bare price, and tuning. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open Critical MeasureTheory Network Network.Flow
open Critical (Spacing)
open Acceleration.Support (Fiber)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open Frontier.Letter.Pairing (complexity)
open Zoom (Signed bareCost raw)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u : ℝ} {V : Finset Site} {ℓ : ℕ}

def stretch (F : Frame κ) (ℓ : ℕ) : Spacing :=
  ⟨(Slot.scale F ℓ).val⁻¹,inv_pos.mpr (Slot.scale F ℓ).property⟩

theorem stretch_mul (F : Frame κ) (ℓ : ℕ) : (stretch F ℓ).val * (Slot.scale F ℓ).val = 1 :=
  inv_mul_cancel₀ (Slot.scale F ℓ).property.ne'

theorem stretch_period (F : Frame κ) (ℓ : ℕ) :
    (stretch F ℓ).val = F.period^((F.long * ℓ : ℕ) : ℤ) := by
  change (Slot.scale F ℓ).val⁻¹ = _
  rw [Slot.scale_lattice,zpow_neg,inv_inv]

def rescale (w : Fiber F u (Slot.scale F ℓ).val V) : Fiber F ((stretch F ℓ).val * u) 1 V := by
  let a := stretch F ℓ
  refine ⟨Slot.shrinkBy a w.val,(legal_scale a _).mpr w.property.1,
    Slot.tuned_shrink F (stretch_period F ℓ) w.property.2.1,fun i => ?_⟩
  obtain ⟨x,hx,hi⟩ := w.property.2.2 i
  refine ⟨x,hx,?_⟩
  change ‖(Item.scale a (w.val.2 i)).center - (1:ℝ) • _‖ +
    F.protect * (Item.scale a (w.val.2 i)).last F.ratio.val < a.val * u
  rw [Item.center_scale,Item.last_scale,← stretch_mul F ℓ,← smul_smul,← smul_sub,
    norm_smul_of_nonneg a.property.le,mul_left_comm F.protect,← mul_add]
  exact mul_lt_mul_of_pos_left hi a.property

theorem rescale_measurable (F : Frame κ) (ℓ : ℕ) (u : ℝ) (V : Finset Site) :
    Measurable (rescale (F := F) (ℓ := ℓ) (u := u) (V := V)) :=
  ((Slot.measurable_shrinkBy _).comp measurable_subtypeVal).subtype_mk

theorem rescale_count (w : Fiber F u (Slot.scale F ℓ).val V) :
    Flow.count (rescale w).val.2 = Flow.count w.val.2 :=
  count_scale (stretch F ℓ) w.val.2

theorem rescale_empty (w : Fiber F u (Slot.scale F ℓ).val V) (hw : w.val = empty) : (rescale w).val = empty := by
  change Slot.shrinkBy (stretch F ℓ) w.val = empty
  rw [hw]
  exact congrArg (fun f : Fin 0 → Item => (⟨0,f⟩ : Flow.Family))
    (funext fun i => Fin.elim0 i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
