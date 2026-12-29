module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Slice

/-! Discard the exceptional pairs by selecting slice classes of positive measure. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open Filter MeasureTheory

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
variable {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
variable {S : Set (A × B)}

private theorem frequently_overlap (hS : MeasurableSet S) :
    ∀ᵐ b ∂ν, (∃ᵐ a ∂μ, (a,b) ∈ S) →
      ∃ᵐ b' ∂ν, ∃ᵐ a ∂μ, (a,b) ∈ S ∧ (a,b') ∈ S := by
  classical
  let p (a : A) := ν (Prod.mk a ⁻¹' S) ≠ 0
  have hp : MeasurableSet {a : A | p a} :=
    (measurableSet_singleton 0).compl.preimage (measurable_measure_prodMk_left hS)
  have hS' : MeasurableSet {x : A × B | x ∈ S → p x.1} :=
    hS.imp (hp.preimage measurable_fst)
  have ha : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, (a,b) ∈ S → p a := .of_forall fun a => by
    by_cases h : p a
    · exact .of_forall fun _ _ => h
    · have hnull : ∀ᵐ b ∂ν, (a,b) ∉ S :=
        not_frequently.mp fun hf => h (frequently_ae_iff.mp hf)
      exact hnull.mono fun _ hn hab => (hn hab).elim
  filter_upwards [(Measure.ae_ae_comm hS').mp ha] with b hb hb'
  have hf : ∃ᵐ a ∂μ, ∃ᵐ b' ∂ν, (a,b) ∈ S ∧ (a,b') ∈ S := by
    refine (hb'.and_eventually hb).mono fun a ⟨hab, h⟩ => ?_
    exact (frequently_ae_iff.mpr (h hab)).mono fun _ hb' => ⟨hab, hb'⟩
  have hcut : MeasurableSet {x : A × B | (x.1,b) ∈ S ∧ x ∈ S} :=
    (hS.preimage (measurable_fst.prodMk measurable_const)).inter hS
  have hs : (∃ᵐ a ∂μ, ∃ᵐ b' ∂ν, (a,b) ∈ S ∧ (a,b') ∈ S) ↔
      ∃ᵐ b' ∂ν, ∃ᵐ a ∂μ, (a,b) ∈ S ∧ (a,b') ∈ S := by
    simpa only [Filter.Frequently, not_not] using
      not_congr (Measure.ae_ae_comm (μ := μ) (ν := ν) hcut.compl)
  exact hs.mp hf

theorem slices_conull (hS : MeasurableSet S)
    (h : ∀ᵐ b ∂ν, ∀ᵐ b' ∂ν, ∀ᵐ a ∂μ, ∀ᵐ a' ∂μ,
      (a,b) ∈ S → (a',b') ∈ S → ((a',b) ∈ S ↔ (a,b') ∈ S)) :
    ∃ good : Set B, (∀ᵐ b ∂ν, b ∈ good) ∧ ∀ b ∈ good, ∀ b' ∈ good,
      (∀ᵐ a ∂μ, (a,b) ∈ S ↔ (a,b') ∈ S) ∨
      (∀ᵐ a ∂μ, ¬ ((a,b) ∈ S ∧ (a,b') ∈ S)) := by
  classical
  let same (b b' : B) := ∀ᵐ a ∂μ, (a,b) ∈ S ↔ (a,b') ∈ S
  let good := {b : B | (∀ᵐ a ∂μ, (a,b) ∉ S) ∨ ∃ᵐ b' ∂ν, same b b'}
  have hs := slices hS h
  refine ⟨good, ?_, ?_⟩
  · filter_upwards [frequently_overlap hS (ν := ν) (μ := μ), hs] with b hfreq hb
    by_cases hzero : ∀ᵐ a ∂μ, (a,b) ∉ S
    · exact Or.inl hzero
    · refine Or.inr ?_
      have hf : ∃ᵐ a ∂μ, (a,b) ∈ S := by
        simpa only [not_not] using (not_eventually.mp hzero)
      exact ((hfreq hf).and_eventually hb).mono fun _ ⟨ho, hd⟩ => hd.resolve_right ho
  · intro b hb b' hb'
    change (∀ᵐ a ∂μ, (a,b) ∉ S) ∨ (∃ᵐ c ∂ν, same b c) at hb
    change (∀ᵐ a ∂μ, (a,b') ∉ S) ∨ (∃ᵐ c ∂ν, same b' c) at hb'
    rcases hb with hn | hb
    · exact Or.inr (hn.mono fun _ hx ha => hx ha.1)
    rcases hb' with hn | hb'
    · exact Or.inr (hn.mono fun _ hx ha => hx ha.2)
    obtain ⟨c, hbc, hc⟩ := (hb.and_eventually hs).exists
    obtain ⟨d, hb'd, hcd⟩ := (hb'.and_eventually hc).exists
    rcases hcd with he | hd
    · left
      filter_upwards [hbc, hb'd, he] with a h₁ h₂ h₃
      exact h₁.trans (h₃.trans h₂.symm)
    · right
      filter_upwards [hbc, hb'd, hd] with a h₁ h₂ h₃ ha
      exact h₃ ⟨h₁.mp ha.1, h₂.mp ha.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
