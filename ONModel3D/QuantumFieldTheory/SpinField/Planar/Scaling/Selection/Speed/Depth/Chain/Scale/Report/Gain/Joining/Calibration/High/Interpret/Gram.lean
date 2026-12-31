module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Stamp

/-! At level zero the bridge is unmarked. Its inverse in the real
printed table is precisely the inverse entering the graph renewal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow Network.Flow.Slot Filter
open Network.Eliminate (low)
open Network.Flow.Joint.Change (exterior)
open Interpret (Stamp Realizes)
open scoped Classical Topology Ring

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)
local notation "W" => Table.Map X.F.Tone

theorem entries : ∀ᶠ v in 𝓝 X.base, ∀ i j,
    entry i j (X.gram v) = bridge X.o η v 0 i j := by
  filter_upwards [ladder_entries X.o η X.valid.paid] with v hv i j
  rw [gram,atLevel_entry,table,adjust,pullback_apply,id_eq,ite_eq_left rfl,one_mul,
    ← atLevel_entry,hv,Frame.rung,one_mul]

theorem identifies : ∀ᶠ v in 𝓝 X.base, ∀ t : Stamp X.h X.m.a X.o v,
    (X.gram v).toLinearMap = Mark.gram X.F t.L := by
  filter_upwards [X.entries] with v hv t
  have hb := Mark.Book.bridge t.ends t.dual t.dilation X.h X.c t.printed
  refine Mark.vector_ext fun j => funext fun i => ?_
  change entry i j (X.gram v) = _
  rw [hv,bridge,t.reads]
  refine Eq.trans ?_ (Mark.Bridge.entry X.F t.L hb i j 0).symm
  refine Finset.sum_congr rfl fun q _ => ?_
  have he : count (X.F.bridge q.1 q.2 0).2 = 0 := by
    rw [Frame.bridge_zero,count_join,Frame.topWord,Frame.lowWord,Pattern.count_at,
      Pattern.count_at]
  rw [weight,he,pow_zero,one_mul]
  rfl

theorem realizes : ∀ᶠ v in 𝓝 X.base, ∀ t : Stamp X.h X.m.a X.o v,
    Realizes X.h X.c X.m.a t.state t.chain (X.gram v)⁻¹ʳ (exterior X.F X.h X.o v) := by
  have hu : IsUnit (X.gram X.base) := X.gram_base.symm ▸ X.m.control.unit
  filter_upwards [X.identifies,X.gram_analytic.continuousAt.tendsto.eventually
    (Units.isOpen.mem_nhds hu)] with v hv he t
  refine ⟨t.positive,t.arms,t.emit X.c,t.gather X.c,fun y => ?_⟩
  have hd : X.gram v (t.D y) = y := by
    change (X.gram v).toLinearMap (t.D y) = y
    rw [hv t,t.dual]
  exact (congrArg (fun z => (X.gram v)⁻¹ʳ z) hd.symm).trans
    (congrArg (fun T : Block κ => T (t.D y)) (Ring.inverse_mul_cancel _ he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
