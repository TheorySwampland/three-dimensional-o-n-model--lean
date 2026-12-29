module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Observed

/-! The spin density bound passes to any two magnetic regions
with a positive gap, on the joint and the independent samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open MeasureTheory Filter

section

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ρ : Measure A} {ν : Measure B} {p : A → B}

theorem diagonal_map (hp : MeasurePreserving p ρ ν) :
    MeasurePreserving (Prod.map p p) (diag ρ) (diag ν) := by
  have hm := hp.measurable.prodMap hp.measurable
  have ha : Measurable (fun x : A => (x,x)) := measurable_id.prodMk measurable_id
  have hb : Measurable (fun x : B => (x,x)) := measurable_id.prodMk measurable_id
  refine ⟨hm,?_⟩
  rw [diag,diag,Measure.map_map hm ha,← hp.map_eq,Measure.map_map hb hp.measurable]
  rfl

theorem preimage_eq (hp : MeasurePreserving p ρ ν) {E : Set B} (he : MeasurableSet E) :
    ρ (p ⁻¹' E) = ν E := by
  rw [← hp.map_eq,Measure.map_apply hp.measurable he]

theorem diagonal_eq {E : Set (A × A)} (he : MeasurableSet E) :
    diag ρ E = ρ ((fun x => (x,x)) ⁻¹' E) :=
  Measure.map_apply (measurable_id.prodMk measurable_id) he

end

open Critical Scaling Filter Set MeasureTheory Transport
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Strong
open Strong.Magnetic (info info_le)
open Cell (information information_le)
open Separation.Transfer (Square)
open Block.Joint (approximate indicator_mem unit_memLp)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {ν : ProbabilityMeasure Ω}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hS : IsRawField S) {U V : Set (Point 2)}

include r hS in
theorem dominated (hν : IsFreeBoundaryState betaChi ν)
    (hg : Block.Distance.Gap (fun n => location (a n) ⁻¹' U)
      (fun n => location (a n) ⁻¹' V)) :
    Dominated μ.toMeasure (info U) (info V) := by
  obtain ⟨C,hC,K,hK⟩ := hg.densities hν
  have hp := UniqueCFT.Entropy.Kosaki.prod_sigma_mono (info_le U) (info_le V)
  intro E he hz
  have hl := observed_pair (U := U) (V := V) r hS
  have hr := hl he
  have he' := hp E he
  have ht := (r.field.prod r.field).measurable he'
  have hw : event (both ρ) ht ∈
      reached (MeasurePreserving.id (both ρ)) (observed_le r U V) :=
    visible_reached _ _ (mem_lpMeas_indicatorConstLp (visible_le _ _) hr _)
  rw [← diagonal_eq he',← preimage_eq (diagonal_map r.field) he']
  refine pass_null (observed_le r U V) hC ?_ ht
    ((preimage_eq (r.field.prod r.field) he').trans hz) hw
  filter_upwards [hK] with n hn T hT s hs
  obtain ⟨t,ht',rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have hm := UniqueCFT.Entropy.Kosaki.prod_sigma_mono
    (information_le _) (information_le _) _ ht'
  rw [measureReal_def,measureReal_def,preimage_eq (diagonal_map (r.mesh n)) hm,
    preimage_eq ((r.mesh n).prod (r.mesh n)) hm,diagonal_eq hm]
  exact event_cost (information_le _) (information_le _) hn.1 hn.2 hT ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
