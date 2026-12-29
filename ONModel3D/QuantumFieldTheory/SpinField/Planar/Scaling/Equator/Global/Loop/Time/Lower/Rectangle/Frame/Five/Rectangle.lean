module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Five.Splice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Definition

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open MeasureTheory Set
open scoped Classical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

variable {ι X : Type*}

private theorem combine_splice (I : Set ι) (p q : ι → X) :
    combine I (fun i => p i.val) (fun i => q i.val) = splice I p q := by
  funext i
  by_cases hi : i ∈ I
  · rw [combine_left I _ _ (⟨i, hi⟩ : I), splice_of_mem p q hi]
  · rw [combine_right I _ _ (⟨i, hi⟩ : ↥(Iᶜ)), splice_of_notMem p q hi]

private theorem splice_self (I : Set ι) (p : ι → X) : splice I p p = p := by
  funext i
  simp [splice]

variable [Fintype ι] [MeasurableSpace X] {P : ι → Measure X}
  [∀ i, IsProbabilityMeasure (P i)] {I : Set ι} {S T : Set (ι → X)}

/-- Equal or disjoint sections yield the missing corner almost everywhere, including
after changing the event on a null set. Coordinates are paired before taking the product. -/
theorem rectangle_pairs (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hst : S =ᵐ[Measure.pi P] T)
    (hs : ∃ good : Set (↥(Iᶜ) → X),
      (∀ᵐ b ∂Measure.pi (fun j : ↥(Iᶜ) => P j.val), b ∈ good) ∧
      ∀ b ∈ good, ∀ b' ∈ good,
        (∀ᵐ a ∂Measure.pi (fun j : I => P j.val), combine I a b ∈ S ↔ combine I a b' ∈ S) ∨
        ∀ᵐ a ∂Measure.pi (fun j : I => P j.val), ¬ (combine I a b ∈ S ∧ combine I a b' ∈ S)) :
    ∀ᵐ z ∂Measure.pi (fun i => (P i).prod (P i)),
      let p : ι → X := fun i => (z i).1
      let q : ι → X := fun i => (z i).2
      p ∈ T → splice I p q ∈ T → splice I q p ∈ T → q ∈ T := by
  classical
  let μ := Measure.pi (fun j : I => P j.val)
  let ν := Measure.pi (fun j : ↥(Iᶜ) => P j.val)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∈ I)
  have hsplit : MeasurePreserving e (Measure.pi P) (μ.prod ν) := by
    convert measurePreserving_piEquivPiSubtypeProd P (· ∈ I) using 4
  have hcombine : Measurable (fun ab : (I → X) × (↥(Iᶜ) → X) => combine I ab.1 ab.2) :=
    e.symm.measurable
  have hequiv : ∀ᵐ b ∂ν, ∀ᵐ a ∂μ, combine I a b ∈ S ↔ combine I a b ∈ T := by
    have hab := (MeasurePreserving.symm e hsplit).quasiMeasurePreserving.tendsto_ae.eventually hst
    have hm := (hS.preimage hcombine).iff (hT.preimage hcombine)
    exact (Measure.ae_ae_comm hm).1 ((Measure.ae_prod_iff_ae_ae hm).1 hab)
  obtain ⟨good, hgood, hsections⟩ := hs
  let R : Set (((I → X) × (I → X)) × ((↥(Iᶜ) → X) × (↥(Iᶜ) → X))) := {w |
    combine I w.1.1 w.2.1 ∈ T → combine I w.1.1 w.2.2 ∈ T →
      combine I w.1.2 w.2.1 ∈ T → combine I w.1.2 w.2.2 ∈ T}
  have hR : MeasurableSet R :=
    (hT.preimage (hcombine.comp (measurable_fst.fst.prodMk measurable_snd.fst))).imp
      ((hT.preimage (hcombine.comp (measurable_fst.fst.prodMk measurable_snd.snd))).imp
        ((hT.preimage (hcombine.comp (measurable_fst.snd.prodMk measurable_snd.fst))).imp
          (hT.preimage (hcombine.comp (measurable_fst.snd.prodMk measurable_snd.snd)))))
  have hae : ∀ᵐ w ∂(μ.prod μ).prod (ν.prod ν), w ∈ R := by
    apply (Measure.ae_prod_iff_ae_ae hR).2
    apply (Measure.ae_ae_comm hR).2
    have hrev : MeasurableSet {v : (↥(Iᶜ) → X) × (↥(Iᶜ) → X) |
        ∀ᵐ w ∂μ.prod μ, (w, v) ∈ R} := by
      simp_rw [ae_iff]
      exact measurableSet_eq_fun (measurable_measure_prodMk_left (hR.preimage measurable_swap).compl)
        measurable_const
    apply (Measure.ae_prod_iff_ae_ae hrev).2
    filter_upwards [hgood, hequiv] with b hb hB
    filter_upwards [hgood, hequiv] with b' hb' hB'
    apply (Measure.ae_prod_iff_ae_ae (hR.preimage (measurable_id.prodMk measurable_const))).2
    rcases hsections b hb b' hb' with heq | hd
    · exact .of_forall fun _ => (hB.and (hB'.and heq)).mono fun _ ⟨h₁, h₂, h₃⟩ _ _ h =>
        h₂.mp (h₃.mp (h₁.mpr h))
    · filter_upwards [hB, hB', hd] with a h₁ h₂ h₃
      exact .of_forall fun _ hp hpq _ => (h₃ ⟨h₁.mpr hp, h₂.mpr hpq⟩).elim
  have hsplit' := measurePreserving_piEquivPiSubtypeProd (fun i => (P i).prod (P i)) (· ∈ I)
  have hleft := measurePreserving_arrowProdEquivProdArrow X X I
    (fun j => P j.val) (fun j => P j.val)
  have hright := measurePreserving_arrowProdEquivProdArrow X X (↥(Iᶜ))
    (fun j => P j.val) (fun j => P j.val)
  have hmap := (hleft.prod hright).comp hsplit'
  filter_upwards [hmap.quasiMeasurePreserving.tendsto_ae.eventually hae] with z hz
  let p : ι → X := fun i => (z i).1
  let q : ι → X := fun i => (z i).2
  change combine I (fun j => p j.val) (fun j => p j.val) ∈ T →
    combine I (fun j => p j.val) (fun j => q j.val) ∈ T →
    combine I (fun j => q j.val) (fun j => p j.val) ∈ T →
    combine I (fun j => q j.val) (fun j => q j.val) ∈ T at hz
  rw [combine_splice I p p, combine_splice I p q, combine_splice I q p, combine_splice I q q,
    splice_self I p, splice_self I q] at hz
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
