module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Discrete.Definition

/-! A positive tuple of labels has representatives in every conull set. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open MeasureTheory Set
open Recovery.Plane.Arm.Product (combine combine_left combine_right)
open scoped Classical

variable {X : Type*} [MeasurableSpace X] {P : Fin 4 → Measure X} {ℓ : Fin 4 → X → ℕ}
    [∀ i, IsProbabilityMeasure (P i)] {S : Set (Fin 4 → X)} {t : Table}

theorem atom_nonempty (i : Fin 4) : Nonempty (Atom P ℓ i) := by
  by_contra hn
  have hz (n : ℕ) : P i {x | ℓ i x = n} = 0 := by
    by_contra hz
    exact hn ⟨⟨n, pos_iff_ne_zero.mpr hz⟩⟩
  have hz' := measure_iUnion_null (μ := P i) hz
  have hcover : (⋃ n : ℕ, {x | ℓ i x = n}) = univ := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, exists_eq', mem_univ]
  rw [hcover, measure_univ] at hz'
  exact one_ne_zero hz'

theorem exists_sample {I : Set (Fin 4)} (v : ∀ i : I, Atom P ℓ i.val)
    {F : (I → X) → Prop} (hF : ∀ᵐ a ∂Rows P I, F a) :
    ∃ a, (∀ i : I, ℓ i.val (a i) = (v i).val) ∧ F a := by
  let B := Set.univ.pi fun i : I => {x | ℓ i.val x = (v i).val}
  have hp : 0 < Rows P I B := by
    rw [Rows, Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (v i).property.ne')
  by_contra! h
  apply hp.ne'
  have hz : ∀ᵐ a ∂Rows P I, a ∉ B := by
    filter_upwards [hF] with a ha hb
    exact h a (fun i => hb i (mem_univ _)) ha
  simpa only [ae_iff, not_not, ofPred_mem_eq] using hz

theorem combine_apply {A : Type*} (I : Set (Fin 4)) (a : I → A) (b : ↥(Iᶜ) → A) (i : Fin 4) :
    combine I a b i = if hi : i ∈ I then a ⟨i,hi⟩ else b ⟨i,hi⟩ := by
  by_cases hi : i ∈ I
  · rw [dite_eq_left hi]
    exact combine_left I a b ⟨i,hi⟩
  · rw [dite_eq_right hi]
    exact combine_right I a b ⟨i,hi⟩

omit [MeasurableSpace X] in
theorem combine_labels (I : Set (Fin 4)) (a : I → X) (b : ↥(Iᶜ) → X) :
    (fun i => ℓ i (combine I a b i)) =
      combine I (fun i => ℓ i.val (a i)) (fun i => ℓ i.val (b i)) := by
  funext i
  by_cases hi : i ∈ I <;> simp only [combine_apply, hi, dite_true, dite_false]

instance rows_probability (I : Set (Fin 4)) : IsProbabilityMeasure (Rows P I) := by
  unfold Rows
  infer_instance

theorem match_rows (hℓ : ∀ i, Measurable (ℓ i)) (hS : MeasurableSet S)
    (hmatch : ∀ᵐ x ∂Measure.pi P, x ∈ S ↔ t (fun i => ℓ i (x i)) = true) (I : Set (Fin 4)) :
    ∀ᵐ b ∂Rows P Iᶜ, ∀ᵐ a ∂Rows P I,
      a ∈ fiber S I b ↔ t (fun i => ℓ i (combine I a b i)) = true := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 4 => X) (· ∈ I)
  have hp : MeasurePreserving e (Measure.pi P) ((Rows P I).prod (Rows P Iᶜ)) := by
    rw [Rows, Rows]
    convert measurePreserving_piEquivPiSubtypeProd P (· ∈ I) using 4
  have he : Measurable (fun p : (I → X) × (↥(Iᶜ) → X) => combine I p.1 p.2) :=
    e.symm.measurable
  have hl : Measurable (fun x : Fin 4 → X => fun i => ℓ i (x i)) :=
    measurable_pi_iff.mpr fun i => (hℓ i).comp (measurable_pi_apply i)
  have ht : Measurable t := measurable_of_countable t
  have hmeas : MeasurableSet {p : (I → X) × (↥(Iᶜ) → X) |
      p.1 ∈ fiber S I p.2 ↔ t (fun i => ℓ i (combine I p.1 p.2 i)) = true} :=
    (hS.preimage he).iff ((measurableSet_singleton true).preimage (ht.comp (hl.comp he)))
  exact (Measure.ae_ae_comm hmeas).mp
    (Measure.ae_ae_of_ae_prod (μ := Rows P I) (ν := Rows P Iᶜ)
      ((MeasurePreserving.symm e hp).quasiMeasurePreserving.ae hmatch))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
