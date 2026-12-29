module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Majority
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Anchor

/-! Positive columns are single level sets of measurable row labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory MeasurableSpace ProbabilityTheory Filter
open scoped Classical

namespace Majority

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] [CountablyGenerated B]

/-- Label a row from the countable test family. Equal rows receive equal
labels and a fixed column meets exactly one label almost everywhere. -/
theorem column (P : Measure A) (Q : Measure B) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {S : Set (A × B)} (hS : MeasurableSet S)
    (hp : ∀ᵐ a ∂P, 0 < Q (Prod.mk a ⁻¹' S))
    (hq : ∀ᵐ b ∂Q, 0 < P {a | (a,b) ∈ S})
    (ha : ∃ good : Set A, (∀ᵐ a ∂P, a ∈ good) ∧ ∀ a ∈ good, ∀ x ∈ good,
      (∀ᵐ b ∂Q, (a,b) ∈ S ↔ (x,b) ∈ S) ∨ ∀ᵐ b ∂Q, ¬ ((a,b) ∈ S ∧ (x,b) ∈ S)) :
    ∀ᵐ b ∂Q, ∃ n : ℕ, ∀ᵐ a ∂P, (a,b) ∈ S ↔ tag Q (Prod.mk a ⁻¹' S) = n := by
  let f (a : A) := tag Q (Prod.mk a ⁻¹' S)
  have hf : Measurable f := measurable_tag (Kernel.const A Q) hS
  let R : Set ((A × A) × B) := {p | (p.1.1,p.2) ∈ S →
    ((p.1.2,p.2) ∈ S ↔ f p.1.2 = f p.1.1)}
  have hR : MeasurableSet R :=
    (hS.preimage (measurable_fst.fst.prodMk measurable_snd)).imp
      ((hS.preimage (measurable_fst.snd.prodMk measurable_snd)).iff
        (measurableSet_eq_fun (hf.comp measurable_fst.snd) (hf.comp measurable_fst.fst)))
  have h : ∀ᵐ p ∂P.prod P, ∀ᵐ b ∂Q, (p,b) ∈ R := by
    obtain ⟨good,hg,hs⟩ := ha
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_ae_measure Q hR)).2
    filter_upwards [hg,hp] with a hga hpa
    filter_upwards [hg,hp] with x hgx hpx
    rcases hs a hga x hgx with he|hd
    · have ht : f a = f x := tag_eq he
      filter_upwards [he] with b hb
      exact fun hab => iff_of_true (hb.mp hab) ht.symm
    · have ht : f a ≠ f x :=
        tag_ne (hS.preimage (measurable_const.prodMk measurable_id))
          (hS.preimage (measurable_const.prodMk measurable_id)) hpa hpx hd
      filter_upwards [hd] with b hb
      exact fun hab => iff_of_false (fun hxb => hb ⟨hab,hxb⟩) ht.symm
  filter_upwards [(Measure.ae_ae_comm hR).mp h,hq] with b hb hpb
  have hmeet : ∃ᵐ a ∂P, (a,b) ∈ S := frequently_ae_iff.mpr hpb.ne'
  obtain ⟨a,ha',hr⟩ := (hmeet.and_eventually (Measure.ae_ae_of_ae_prod hb)).exists
  exact ⟨f a,hr.mono fun _ hx => hx ha'⟩

end Majority

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
