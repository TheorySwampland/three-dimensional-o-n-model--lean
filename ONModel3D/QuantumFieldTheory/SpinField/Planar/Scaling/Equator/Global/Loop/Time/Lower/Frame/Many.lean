module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Proper
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! The conditional chart of a family of codes. Refreshing one slot gives the
null events of the corresponding two-hole chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory Filter ProbabilityTheory
open Critical
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Arm.Product (Chart Code Records Omit redraw measurable_redraw)

variable {ι : Type} {μ : FieldLaw 2} {h : ι → Set ℂ}

/-- The common code is sampled first, then each slot from its conditional law. -/
def Codes.chart (K : Codes μ h) (E : Set (Code × (ι → Code))) (hE : MeasurableSet E) : Chart ι Code Code where
  base := μ.toMeasure.map K.c
  prob := (Measure.isProbabilityMeasure_map_iff K.measurable_common.aemeasurable).2 inferInstance
  slot i := (μ.toMeasure.map (fun φ => (K.c φ,K.x i φ))).condKernel
  markov i := by
    have := (Measure.isProbabilityMeasure_map_iff
      (K.measurable_common.prodMk (K.measurable_slot i)).aemeasurable (μ := μ.toMeasure)).2 inferInstance
    infer_instance
  event := E
  measurable := hE

theorem Codes.chart_joint (K : Codes μ h) (E : Set (Code × (ι → Code))) (hE : MeasurableSet E) (i : ι) :
    (K.chart E hE).base.compProd ((K.chart E hE).slot i) =
      μ.toMeasure.map (fun φ => (K.c φ,K.x i φ)) := by
  have hf := Measure.fst_map_prodMk (μ := μ.toMeasure) K.measurable_common (K.measurable_slot i)
  have := (Measure.isProbabilityMeasure_map_iff
    (K.measurable_common.prodMk (K.measurable_slot i)).aemeasurable (μ := μ.toMeasure)).2 inferInstance
  change (μ.toMeasure.map K.c).compProd (μ.toMeasure.map (fun φ => (K.c φ,K.x i φ))).condKernel = _
  rw [← hf]
  exact Measure.disintegrate _ _

private theorem two_null (p : Chart (Fin 2) Code Code) {T : Set (Code × (Fin 2 → Code))}
    (hT : MeasurableSet T) :
    p.law T = 0 ↔ ∀ᵐ z ∂p.base.compProd (p.slot 1), p.slot 0 z.1 {a | (z.1,![a,z.2]) ∈ T} = 0 := by
  have hm : MeasurableSet {z : (Code × Code) × Code | (z.1.1,![z.2,z.1.2]) ∈ T} := by
    refine (measurable_fst.fst.prodMk (measurable_pi_iff.mpr fun i => ?_)) hT
    fin_cases i
    · exact measurable_snd
    · exact measurable_fst.snd
  have hz : MeasurableSet {z : Code × Code | p.slot 0 z.1 {a | (z.1,![a,z.2]) ∈ T} = 0} :=
    measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left
      (κ := (p.slot 0).comap Prod.fst measurable_fst) hm) measurable_const
  rw [measure_eq_zero_iff_ae_notMem,p.law_ae hT.compl,Measure.ae_compProd_iff hz]
  refine eventually_congr (.of_forall fun c => ?_)
  have hTc : MeasurableSet {x : Fin 2 → Code | (c,x) ∉ T} := measurable_prodMk_left hT.compl
  let ξ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Code)
  have hp : MeasurePreserving ξ (Measure.pi (fun i => p.slot i c)) ((p.slot 0 c).prod (p.slot 1 c)) :=
    measurePreserving_piFinTwo (fun i => p.slot i c)
  have hξ (x : Fin 2 → Code) : ![(ξ x).1,(ξ x).2] = x := by
    funext i
    fin_cases i <;> rfl
  have hq : MeasurableSet {z : Code × Code | (c,![z.1,z.2]) ∉ T} := by
    refine (measurable_const.prodMk (measurable_pi_iff.mpr fun i => ?_)) hT.compl
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
  have h₁ : (∀ᵐ x ∂Measure.pi (fun i => p.slot i c), (c,x) ∉ T) ↔
      ∀ᵐ z ∂(p.slot 0 c).prod (p.slot 1 c), (c,![z.1,z.2]) ∉ T := by
    rw [← hp.map_eq,ae_map_iff hp.measurable.aemeasurable hq]
    refine eventually_congr (.of_forall fun x => ?_)
    rw [hξ]
  rw [h₁,← Measure.prod_swap,ae_map_iff measurable_swap.aemeasurable hq]
  refine (Measure.ae_prod_iff_ae_ae (μ := p.slot 1 c) (ν := p.slot 0 c)
    (p := fun z => (c,![z.2,z.1]) ∉ T) (measurable_swap hq)).trans ?_
  refine eventually_congr (.of_forall fun b => ?_)
  exact (measure_eq_zero_iff_ae_notMem (μ := p.slot 0 c) (s := {a | (c,![a,b]) ∈ T})).symm

section Family

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {j : space μ →ₗᵢ[ℂ] H}
    [DecidableEq ι]
    {i : ι} (P : Pairing Ω M D j (h i) (others h i)) (K : Codes μ h)
    {E : Set (Code × (ι → Code))} {hE : MeasurableSet E}
    (r : Records (K.chart E hE) P.q (sides i))
    (hc : K.c =ᵐ[μ.toMeasure] r.base ∘ P.record.c)
    (hr : K.read =ᵐ[μ.toMeasure] r.map ∘ P.record.read)

/-- The slot chosen for the first side, as a function of the common code and the first slot. -/
def own (z : Code × Code) : Code := r.slot i z.1 (fun _ => z.2)

theorem measurable_own : Measurable (own P K r) :=
  (r.measurable_slot i).comp (measurable_fst.prodMk (measurable_pi_iff.mpr fun _ => measurable_snd))

theorem own_eq (z : Code × (Fin 2 → Code)) : (r.map z).2 i = own P K r (z.1,z.2 0) := by
  change r.slot i z.1 (fun m => z.2 m.val) = r.slot i z.1 (fun _ => z.2 0)
  congr 1
  funext m
  have hm : m.val = if i = i then 0 else 1 := m.property
  rw [hm,ite_eq_left rfl]

include hc hr in
/-- The conditional law of a slot is the image of the first conditional law. -/
theorem slot_image : ∀ᵐ φ ∂μ.toMeasure, (K.chart E hE).slot i (K.c φ) =
    (P.q.slot 0 (P.record.c φ)).map (fun a => own P K r (P.record.c φ,a)) := by
  have hset : outside μ (⋃ k, ![h i,others h i] k) = outside μ (⋃ k, h k) := by
    rw [union_pair,union_others]
  obtain ⟨g,hg,eg⟩ := read_code K.generates_c (hset ▸ P.record.codes.measurable_c)
  refine slot_eq μ.toMeasure P.record.codes.measurable_common (P.record.codes.measurable_slot 0)
    K.measurable_common (K.measurable_slot i) (P.q.slot 0) ((K.chart E hE).slot i)
    (by
      rw [show μ.toMeasure.map P.record.codes.c = P.q.base from P.record.base.symm]
      exact P.record.joint 0) (K.chart_joint E hE i) r.measurable_base hg (measurable_own P K r) hc eg ?_
  filter_upwards [hr] with φ hφ
  have he := congrFun (congrArg Prod.snd hφ) i
  change K.x i φ = (r.map (P.record.read φ)).2 i at he
  rw [he,own_eq]
  rfl

include hc hr in
/-- Events formed from a second-side reading and the chosen slot are null in
the two-hole chart exactly when a fresh sample of the slot misses them. -/
theorem fresh_null {Z : Type*} [MeasurableSpace Z] {w : Code × Code → Z} (hw : Measurable w)
    {T : Set (Z × Code)} (hT : MeasurableSet T) :
    P.q.law {z | (w (z.1,z.2 1),own P K r (z.1,z.2 0)) ∈ T} = 0 ↔
      ∀ᵐ φ ∂μ.toMeasure, (K.chart E hE).slot i (K.c φ)
        {x | (w (P.record.c φ,P.record.x 1 φ),x) ∈ T} = 0 := by
  have hm : MeasurableSet {z : Code × (Fin 2 → Code) | (w (z.1,z.2 1),own P K r (z.1,z.2 0)) ∈ T} :=
    ((hw.comp (measurable_fst.prodMk ((measurable_pi_apply 1).comp measurable_snd))).prodMk
      ((measurable_own P K r).comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)))) hT
  have hq : MeasurableSet {z : (Code × Code) × Code | (w z.1,own P K r (z.1.1,z.2)) ∈ T} :=
    ((hw.comp measurable_fst).prodMk ((measurable_own P K r).comp
      (measurable_fst.fst.prodMk measurable_snd))) hT
  have hz : MeasurableSet {z : Code × Code | P.q.slot 0 z.1 {a | (w z,own P K r (z.1,a)) ∈ T} = 0} :=
    measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left
      (κ := (P.q.slot 0).comap Prod.fst measurable_fst) hq) measurable_const
  rw [two_null P.q hm,P.record.joint 1]
  refine (ae_map_iff (p := fun z => P.q.slot 0 z.1 {a | (w z,own P K r (z.1,a)) ∈ T} = 0)
    (P.record.codes.measurable_common.prodMk (P.record.codes.measurable_slot 1)).aemeasurable hz).trans ?_
  refine eventually_congr ?_
  filter_upwards [slot_image P K r hc hr] with φ hφ
  have hm₁ : Measurable (fun a => own P K r (P.record.c φ,a)) :=
    (measurable_own P K r).comp measurable_prodMk_left
  have hm₂ : MeasurableSet {x | (w (P.record.c φ,P.record.x 1 φ),x) ∈ T} := measurable_prodMk_left hT
  rw [hφ,Measure.map_apply hm₁ hm₂]
  rfl

include hc hr in
/-- The two-hole chart has the null events of one conditional refreshment. -/
theorem refresh_null (S : Set (Code × (ι → Code))) (hS : MeasurableSet S) :
    P.q.law (r.map ⁻¹' S) = 0 ↔ (K.chart E hE).refresh i (μ.toMeasure.map K.read) S = 0 := by
  let w (z : Code × Code) : Code × (ι → Code) := (r.base z.1,fun k => r.slot k z.1 (fun _ => z.2))
  have hw : Measurable w := (r.measurable_base.comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun k => (r.measurable_slot k).comp
      (measurable_fst.prodMk (measurable_pi_iff.mpr fun _ => measurable_snd)))
  let T : Set ((Code × (ι → Code)) × Code) := (fun p => redraw i p.1 p.2) ⁻¹' S
  have hT : MeasurableSet T := measurable_redraw i hS
  have hsplit (z : Code × (Fin 2 → Code)) :
      redraw i (w (z.1,z.2 1)) (own P K r (z.1,z.2 0)) = r.map z := by
    refine Prod.ext rfl (funext fun k => ?_)
    by_cases hk : k = i
    · subst k
      change Function.update _ i _ i = _
      rw [Function.update_self,own_eq]
    · change Function.update _ i _ k = _
      rw [Function.update_of_ne hk]
      change r.slot k z.1 (fun _ => z.2 1) = r.slot k z.1 (fun m => z.2 m.val)
      congr 1
      funext m
      have hm : m.val = if k = i then 0 else 1 := m.property
      rw [hm,ite_eq_right hk]
  have he : r.map ⁻¹' S = {z | (w (z.1,z.2 1),own P K r (z.1,z.2 0)) ∈ T} := by
    ext z
    change r.map z ∈ S ↔ redraw i (w (z.1,z.2 1)) (own P K r (z.1,z.2 0)) ∈ S
    rw [hsplit]
  have := (Measure.isProbabilityMeasure_map_iff K.measurable_read.aemeasurable (μ := μ.toMeasure)).2 inferInstance
  rw [he,fresh_null P K r hc hr hw hT,Chart.refresh_null _ i _ hS,
    ae_map_iff K.measurable_read.aemeasurable
      (measurableSet_eq_fun (Chart.measurable_refresh_slice _ i hS) measurable_const)]
  refine eventually_congr ?_
  filter_upwards [hr] with φ hφ
  have hs : {x | (w (P.record.c φ,P.record.x 1 φ),x) ∈ T} = {x | redraw i (K.read φ) x ∈ S} := by
    ext x
    change redraw i (w (P.record.c φ,P.record.x 1 φ)) x ∈ S ↔ _
    have hh : redraw i (w (P.record.c φ,P.record.x 1 φ)) x = redraw i (K.read φ) x := by
      rw [hφ]
      refine Prod.ext rfl (funext fun k => ?_)
      by_cases hk : k = i
      · subst k
        change Function.update _ i _ i = Function.update _ i _ i
        rw [Function.update_self,Function.update_self]
      · change Function.update _ i _ k = Function.update _ i _ k
        rw [Function.update_of_ne hk,Function.update_of_ne hk]
        have ht := congrFun (congrArg Prod.snd (hsplit (P.record.read φ))) k
        change Function.update _ i _ k = _ at ht
        rw [Function.update_of_ne hk] at ht
        exact ht
    rw [hh]
    rfl
  rw [hs]
  rfl

end Family

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
