module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Moving.Compress

/-! Remove the mark price at fixed positive width, keeping the ordinary reference table fixed while the chart varies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow Network.Flow.Slot Filter
open Eliminate (low)
open Letter.Period.Magnetic
open scoped Classical Topology

variable {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η) (hd : 3 ≤ d)

local notation "W" => Table.Map X.F.Tone
local notation "E" => Mass X.F u

def ordinaryTone (hd : 3 ≤ d) : W →L[ℝ] W :=
  pullback id measurable_id (fun q => (X.m.a⁻¹)^count q.val.val.2)
    ((measurable_marks X.m.a⁻¹).comp (measurable_subtypeVal.comp measurable_subtypeVal))
    zero_le_one (fun _ => by
      rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr X.m.positive.le) _)]
      exact pow_le_one₀ (inv_nonneg.mpr X.m.positive.le) (inv_le_one_of_one_le₀ (X.one_le hd)))

theorem origin_eq (v : W) : X.origin hd v = X.ordinaryTone hd v := by
  apply Table.ext
  intro t
  change X.m.a⁻¹ ^ count t.val.val.2 * X.F.put X.o η.width v (η.width,t.val) =
    X.m.a⁻¹ ^ count t.val.val.2 * v t
  rw [X.F.put_apply]

theorem origin_analytic (v : W) : AnalyticAt ℝ (X.origin hd) v := by
  rw [funext (X.origin_eq hd)]
  exact (X.ordinaryTone hd).analyticAt v

theorem origin_base : X.origin hd X.base = X.F.slice (X.plain hd) η.width := by
  change X.F.slice (unweight (X.one_le hd)
    (X.F.put X.o η.width (X.F.slice X.o η.width))) η.width = _
  rw [X.F.put_slice]
  rfl

theorem put_origin (v : W) :
    X.F.put (X.plain hd) η.width (X.origin hd v) = X.ordinaryTable hd v := by
  apply Table.ext
  intro q
  by_cases h : ∃ t, X.F.lay η.width t = q
  · obtain ⟨t,rfl⟩ := h
    rw [Frame.lay,X.F.put_apply]
    rfl
  change X.plain hd q + X.F.inject η.width (X.origin hd v - X.F.slice (X.plain hd) η.width) q = _
  rw [X.F.inject_other _ _ h,add_zero]
  change X.m.a⁻¹ ^ count q.2.val.2 * X.o q =
    X.m.a⁻¹ ^ count q.2.val.2 * (X.o q + X.F.inject η.width (v - X.F.slice X.o η.width) q)
  rw [X.F.inject_other _ _ h,add_zero]

theorem old_view (v : W) (O : Family) :
    X.viewOld hd v O = pairing X.h.fit.one X.h.upper η O (X.plain hd) (X.origin hd v) := by
  rw [viewOld,pairing,pairing,readAt,readAt,X.put_origin,origin,X.F.put_slice]

theorem old_ladder :
    ∀ᶠ v in 𝓝 X.base, ladders (X.ordinaryTable hd v) η (X.origin hd v) =
      ladders (X.plain hd) η (X.origin hd v) := by
  have h := (X.origin_analytic hd X.base).continuousAt.tendsto
  rw [X.origin_base] at h
  filter_upwards [h.eventually (sampled_entry η (X.F.ladders (X.plain hd)) rfl)] with v hv
  have hs := (sampled_entry η (X.F.ladders (X.ordinaryTable hd v)) rfl).self_of_nhds
  apply Table.ext
  intro i
  refine (hs i).trans (Eq.trans ?_ (hv i).symm)
  rw [X.put_origin,X.F.put_slice]
  rfl

theorem old_factor :
    ∀ᶠ v in 𝓝 X.base, factor (X.ordinaryTable hd v) η (X.origin hd v) =
      factor (X.plain hd) η (X.origin hd v) := by
  have h := (X.origin_analytic hd X.base).continuousAt.tendsto
  rw [X.origin_base] at h
  filter_upwards [h.eventually (factor_formula (X.plain hd) η X.valid.paid)] with v hv
  have hs := (factor_formula (X.ordinaryTable hd v) η X.valid.paid).self_of_nhds
  rw [hv,X.put_origin,origin,hs,X.F.put_slice]

theorem old_projection (h : Room X.F u η (X.F.ratio.val^(Δ+2*σ))) (k n : ℕ) (c : Fin 2) :
    ∀ᶠ v in 𝓝 X.base, h.replacement X.c (X.ordinaryTable hd v) k n c (X.origin hd v) =
      h.replacement X.c (X.plain hd) k n c (X.origin hd v) := by
  filter_upwards [X.old_factor hd,X.old_ladder hd] with v hf hl
  have ho (O : Family) :
      pairing h.fit.one h.upper η O (X.ordinaryTable hd v) (X.origin hd v) =
        pairing h.fit.one h.upper η O (X.plain hd) (X.origin hd v) := X.old_view hd v O
  simp only [Room.replacement,Room.first,Room.phi,dimension,Room.probe,Room.residual,
    Room.kernel,inverse,outer,Slot.row,hf,hl,ho]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
