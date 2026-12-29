module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Coordinates

/-! A refinement reads each old slot from the new exterior and the slots
into which it was divided. An exterior slot that was not divided retains
all its old positive-probability labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory
open scoped Classical

variable {I C X I' C' X' : Type*} [MeasurableSpace C] [MeasurableSpace X]
  [MeasurableSpace C'] [MeasurableSpace X']
  {q : Chart I C X} {q' : Chart I' C' X'} {J : I → Set I'}

/-- The new record needed to read each earlier slot. -/
structure Records (q : Chart I C X) (q' : Chart I' C' X') (J : I → Set I') where
  base : C' → C
  slot : ∀ i, C' → (J i → X') → X
  measurable_base : Measurable base
  measurable_slot : ∀ i, Measurable (fun z : C' × (J i → X') => slot i z.1 z.2)

namespace Records

variable (r : Records q q' J)

def map (z : C' × (I' → X')) : C × (I → X) :=
  (r.base z.1, fun i => r.slot i z.1 (fun j => z.2 j.val))

theorem measurable_map : Measurable r.map := by
  refine (r.measurable_base.comp measurable_fst).prodMk (measurable_pi_iff.mpr fun i => ?_)
  exact (r.measurable_slot i).comp
    (measurable_fst.prodMk (measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply j.val).comp measurable_snd))

theorem measurable_at (i : I) (c : C') : Measurable (r.slot i c) :=
  (r.measurable_slot i).comp (measurable_const.prodMk measurable_id)

end Records

variable [Fintype I] [Fintype I']

/-- An unsplit slot retains positive sectional mass, including after
conditioning on the additional exterior record. -/
def Records.Outer (r : Records q q' J) : Prop :=
  ∀ i, (J i).ncard = 1 → ∀ᵐ c ∂q'.base,
    q.slot i (r.base c) ≪ (q'.rows (J i) c).map (r.slot i c)

structure Refinement (q : Chart I C X) (q' : Chart I' C' X') (J : I → Set I')
    extends Records q q' J where
  ac : q'.law.map toRecords.map ≪ q.law
  event : ∀ᵐ z ∂q'.law, z ∈ q'.event ↔ toRecords.map z ∈ q.event
  outer : toRecords.Outer

namespace Refinement

variable (r : Refinement q q' J)

theorem pull {P : C × (I → X) → Prop} (hm : MeasurableSet {z | P z})
    (h : ∀ᵐ z ∂q.law, P z) : ∀ᵐ z ∂q'.law, P (r.map z) :=
  (ae_map_iff r.measurable_map.aemeasurable hm).mp (r.ac.ae_le h)

theorem visible (i : I) (hi : (J i).ncard = 1) :
    ∀ᵐ c ∂q'.base, ∀ S : Set X, MeasurableSet S →
      0 < q.slot i (r.base c) S → 0 < q'.rows (J i) c (r.slot i c ⁻¹' S) := by
  filter_upwards [r.outer i hi] with c hc
  intro S hs h
  rw [← Measure.map_apply (r.measurable_at i c) hs]
  exact bot_lt_iff_ne_bot.mpr (fun he => h.ne' (hc he))

end Refinement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
