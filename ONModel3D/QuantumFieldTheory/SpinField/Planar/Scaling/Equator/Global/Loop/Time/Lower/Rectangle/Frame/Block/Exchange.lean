module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Definition

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open MeasureTheory Set
open scoped Classical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]

/-- Use the second independent sample at the coordinates in `J` and the first elsewhere. -/
noncomputable def mixed (J : Finset ι) (z : ι → X × X) : ι → X :=
  fun i => if i ∈ J then (z i).2 else (z i).1

theorem block_exchange (P : ι → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (ℓ : ι → X → ℕ) (hℓ : ∀ i, Measurable (ℓ i)) {S : Set (ι → X)} (hS : MeasurableSet S)
    (J : Finset ι) (i : ι) (hJ : i ∉ J)
    (h : let I : Set ι := {i}
      ∀ᵐ b ∂Measure.pi (fun j : ↥(Iᶜ) => P j.val),
        ∃ n : ℕ, ∀ᵐ a ∂Measure.pi (fun j : I => P j.val),
          combine I a b ∈ S ↔ ℓ i (a ⟨i, by simp [I]⟩) = n) :
    ∀ᵐ z ∂Measure.pi (fun j => (P j).prod (P j)),
      ℓ i (z i).2 = ℓ i (z i).1 → (mixed J z ∈ S ↔ mixed (insert i J) z ∈ S) := by
  classical
  let I : Set ι := {i}
  let e : I := ⟨i, by simp [I]⟩
  let μ := Measure.pi (fun j : I => P j.val)
  let ν := Measure.pi (fun j : ↥(Iᶜ) => P j.val)
  let R : Set (((I → X) × (I → X)) × (↥(Iᶜ) → X)) := {p |
    ℓ i (p.1.2 e) = ℓ i (p.1.1 e) →
      (combine I p.1.1 p.2 ∈ S ↔ combine I p.1.2 p.2 ∈ S)}
  have hmcombine : Measurable (fun p : (I → X) × (↥(Iᶜ) → X) => combine I p.1 p.2) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∈ I)).symm.measurable
  have hR : MeasurableSet R := by
    refine (measurableSet_eq_fun ?_ ?_).imp
      ((hS.preimage (hmcombine.comp (measurable_fst.fst.prodMk measurable_snd))).iff
        (hS.preimage (hmcombine.comp (measurable_fst.snd.prodMk measurable_snd))))
    · exact (hℓ i).comp ((measurable_pi_apply e).comp measurable_fst.snd)
    · exact (hℓ i).comp ((measurable_pi_apply e).comp measurable_fst.fst)
  have hae : ∀ᵐ p ∂(μ.prod μ).prod ν, p ∈ R := by
    apply (Measure.ae_prod_iff_ae_ae hR).2
    apply (Measure.ae_ae_comm hR).2
    filter_upwards [h] with b hb
    obtain ⟨n, hn⟩ := hb
    apply (Measure.ae_prod_iff_ae_ae
      (hR.preimage (measurable_id.prodMk measurable_const))).2
    filter_upwards [hn] with a ha
    filter_upwards [hn] with a' ha' heq
    change combine I a b ∈ S ↔ ℓ i (a e) = n at ha
    change combine I a' b ∈ S ↔ ℓ i (a' e) = n at ha'
    change ℓ i (a' e) = ℓ i (a e) at heq
    rw [heq] at ha'
    exact ha.trans ha'.symm
  let rest (b : ↥(Iᶜ) → X × X) (j : ↥(Iᶜ)) :=
    if j.val ∈ J then (b j).2 else (b j).1
  have hrest : MeasurePreserving rest
      (Measure.pi (fun j : ↥(Iᶜ) => (P j.val).prod (P j.val))) ν := by
    refine measurePreserving_pi (fun j : ↥(Iᶜ) => (P j.val).prod (P j.val))
      (fun j => P j.val) (f := fun j p => if j.val ∈ J then p.2 else p.1) ?_
    intro j
    split_ifs
    · exact measurePreserving_snd
    · exact measurePreserving_fst
  have hsplit : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X × X) (· ∈ I))
      (Measure.pi (fun j => (P j).prod (P j)))
      ((Measure.pi (fun j : I => (P j.val).prod (P j.val))).prod
        (Measure.pi (fun j : ↥(Iᶜ) => (P j.val).prod (P j.val)))) := by
    convert measurePreserving_piEquivPiSubtypeProd (fun j => (P j).prod (P j)) (· ∈ I) using 4
  have hpair := measurePreserving_arrowProdEquivProdArrow X X I
    (fun j => P j.val) (fun j => P j.val)
  have hmap := (hpair.prod hrest).comp hsplit
  filter_upwards [hmap.quasiMeasurePreserving.tendsto_ae.eventually hae] with z hz heq
  change ((fun j : I => (z j.val).1, fun j : I => (z j.val).2),
    rest (fun j => z j.val)) ∈ R at hz
  have h₁ : mixed J z = combine I (fun j => (z j.val).1) (rest (fun j => z j.val)) := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [combine_left I _ _ e]
      simp [mixed, hJ, e]
    · rw [combine_right I _ _ (⟨j, by simp [I, hj]⟩ : ↥(Iᶜ))]
      rfl
  have h₂ : mixed (insert i J) z =
      combine I (fun j => (z j.val).2) (rest (fun j => z j.val)) := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [combine_left I _ _ e]
      simp [mixed, e]
    · rw [combine_right I _ _ (⟨j, by simp [I, hj]⟩ : ↥(Iᶜ))]
      simp [mixed, rest, Finset.mem_insert, hj]
  rw [h₁, h₂]
  exact hz heq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
