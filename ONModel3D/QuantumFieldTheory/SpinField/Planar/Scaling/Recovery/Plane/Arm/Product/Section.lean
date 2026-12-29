module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Slice.Conull

/-! The complementary coordinates inherit their conditional marginal
law. Absolute continuity after restricting to the event makes the
sections positive almost everywhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open Filter MeasureTheory ProbabilityTheory
open scoped Classical

variable {ι C X : Type*}

def drop (I : Set ι) : C × (ι → X) → C × (↥(Iᶜ) → X) :=
  fun z => (z.1, fun i => z.2 i.val)

variable [MeasurableSpace C] [MeasurableSpace X]

theorem measurable_drop (I : Set ι) : Measurable (drop (C := C) (X := X) I) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply i.val).comp measurable_snd)

private theorem measurable_combine (I : Set ι) :
    Measurable (fun ab : (I → X) × (↥(Iᶜ) → X) => combine I ab.1 ab.2) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∈ I)).symm.measurable

namespace Chart

variable (q : Chart ι C X) (I : Set ι)

private theorem measurable_section (c : C) :
    MeasurableSet {ab : (I → X) × (↥(Iᶜ) → X) | ab.1 ∈ q.slice I c ab.2} :=
  q.measurable.preimage (measurable_const.prodMk (measurable_combine I))

variable [Fintype ι]

private theorem drop_fiber (c : C) :
    MeasurePreserving (fun (x : ι → X) (i : ↥(Iᶜ)) => x i.val)
      (Measure.pi (fun i => q.slot i c)) (q.rows Iᶜ c) := by
  have hs : MeasurePreserving (Prod.snd : (I → X) × (↥(Iᶜ) → X) → _)
      ((q.rows I c).prod (q.rows Iᶜ c)) (q.rows Iᶜ c) := measurePreserving_snd
  exact hs.comp (q.split_preserving I c)

theorem drop_preserving :
    MeasurePreserving (drop I) q.law (q.base.compProd (q.rows Iᶜ)) := by
  refine ⟨measurable_drop I, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (measurable_drop I) hs, Chart.law, Product.law,
    Measure.compProd_apply (hs.preimage (measurable_drop I)), Measure.compProd_apply hs]
  refine lintegral_congr fun c => ?_
  rw [joint_apply]
  exact (q.drop_fiber I c).measure_preimage (measurable_prodMk_left hs).nullMeasurableSet

theorem positive (h : q.base.compProd (q.rows Iᶜ) ≪ (q.law.restrict q.event).map (drop I)) :
    q.Positive I := by
  let good : Set (C × (↥(Iᶜ) → X)) := {z | 0 < q.rows I z.1 (q.slice I z.1 z.2)}
  have hg : MeasurableSet good := by
    let S : Set ((C × (↥(Iᶜ) → X)) × (I → X)) :=
      {p | (p.1.1, combine I p.2 p.1.2) ∈ q.event}
    have hS : MeasurableSet S := q.measurable.preimage
      (measurable_fst.fst.prodMk ((measurable_combine I).comp
        (measurable_snd.prodMk measurable_fst.snd)))
    exact measurableSet_lt measurable_const
      (Kernel.measurable_kernel_prodMk_left (κ := (q.rows I).prodMkRight (↥(Iᶜ) → X)) hS)
  have hfull : ∀ᵐ z ∂q.law, z ∈ q.event → drop I z ∈ good := by
    apply (q.law_ae (q.measurable.imp (hg.preimage (measurable_drop I)))).2
    refine .of_forall fun c => ?_
    have hmeas : MeasurableSet {ab : (I → X) × (↥(Iᶜ) → X) |
        ab.1 ∈ q.slice I c ab.2 → (c, ab.2) ∈ good} :=
      (q.measurable_section I c).imp (hg.preimage (measurable_const.prodMk measurable_snd))
    have hcond (b : ↥(Iᶜ) → X) :
        ∀ᵐ a ∂q.rows I c, a ∈ q.slice I c b → (c,b) ∈ good := by
      by_cases hz : q.rows I c (q.slice I c b) = 0
      · have hn : ∀ᵐ a ∂q.rows I c, a ∉ q.slice I c b := ae_iff.mpr (by simpa using hz)
        exact hn.mono fun _ hn ha => (hn ha).elim
      · exact .of_forall fun _ _ => bot_lt_iff_ne_bot.mpr hz
    have hab : ∀ᵐ ab ∂(q.rows I c).prod (q.rows Iᶜ c),
        ab.1 ∈ q.slice I c ab.2 → (c, ab.2) ∈ good :=
      (Measure.ae_prod_iff_ae_ae hmeas).2
        ((Measure.ae_ae_comm hmeas).2 (.of_forall hcond))
    refine ((q.split_preserving I c).quasiMeasurePreserving.ae hab).mono fun x hx hxevent => hx ?_
    change (c, (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∈ I)).symm
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∈ I) x)) ∈ q.event
    rwa [MeasurableEquiv.symm_apply_apply]
  have hmap : ∀ᵐ z ∂(q.law.restrict q.event).map (drop I), z ∈ good :=
    (ae_map_iff (measurable_drop I).aemeasurable hg).2 ((ae_restrict_iff' q.measurable).2 hfull)
  exact (Measure.ae_compProd_iff hg).1 (h.ae_le hmap)

theorem slices (h : ∀ᵐ c ∂q.base, ∀ᵐ b ∂q.rows Iᶜ c, ∀ᵐ b' ∂q.rows Iᶜ c,
    ∀ᵐ a ∂q.rows I c, ∀ᵐ a' ∂q.rows I c, a ∈ q.slice I c b → a' ∈ q.slice I c b' →
      (a' ∈ q.slice I c b ↔ a ∈ q.slice I c b')) : q.Slices I := by
  unfold Slices
  filter_upwards [h] with c hc
  exact Product.slices_conull (q.measurable_section I c) hc

end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
