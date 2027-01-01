module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Annulus

/-! One bounded site table for all inner and outer diagrams, with two independent prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe

open MeasureTheory Network Network.Flow Finset Critical
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Recovery (Exterior)
open Letter.Period.Magnetic.Initial (Tested)
open Slot (Mass ValidLocal price price_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v : ℝ}
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (hvu : v ≤ u) (hv : v < 1/2)
    (θ : Wide) (o : F.Tables)

def site : Flow.Site F.ratio.val F.cost 1 (Slot.Local F u × Slot.Local F v) where
  width _ := θ.width
  family p := join p.1.val p.2.val
  factor p := if Clear F v p.1.val then (Slot.price F θ.val p.1.val * Slot.price F θ.val p.2.val)⁻¹ else 0
  width_measurable := measurable_const
  family_measurable := measurable_join.comp ((measurable_subtypeVal.comp measurable_fst).prodMk
    (measurable_subtypeVal.comp measurable_snd))
  factor_measurable := Measurable.ite
    ((measurable_subtypeVal.comp measurable_fst) measurable_clear)
    ((((Slot.measurable_price F θ.val).comp (measurable_subtypeVal.comp measurable_fst)).mul
      ((Slot.measurable_price F θ.val).comp (measurable_subtypeVal.comp measurable_snd))).inv)
    measurable_const
  positive _ := θ.nonneg
  nonneg := zero_le_one
  pays p := by
    split_ifs with h
    · exact cost hA hu hvu θ h p.2
    rw [abs_zero,zero_mul]
    exact zero_le_one

def pair : Table.Map (Slot.Local F u × Slot.Local F v) :=
  (site hA hu hvu θ).read F.ratio.property F.cost_pos F.period_pos o

theorem slice (x : Slot.Local F u) :
    N.slice x (pair hA hu hvu θ o) =
      if Clear F v x.val then (Slot.price F θ.val x.val)⁻¹ •
        Slot.readAt hA hv θ x.val o (F.slice o θ.width) else 0 := by
  apply Table.ext
  intro y
  rw [N.slice_apply,pair,Flow.Site.read_apply]
  dsimp only [site]
  split_ifs
  · change _ = (Slot.price F θ.val x.val)⁻¹ * Slot.readAt hA hv θ x.val o (F.slice o θ.width) y
    rw [Slot.readAt,F.put_slice,Flow.Site.read_apply]
    dsimp only [Slot.readSite]
    rw [mul_inv,mul_assoc]
  rw [zero_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
