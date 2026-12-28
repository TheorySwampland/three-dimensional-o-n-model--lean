module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Link
import ONModel3D.StatisticalMechanics.Cylinder
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent

/-! A predictive function is determined by its integrals over the
words in all sufficiently large terminal boxes. The proof works on
different underlying probability spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open MeasureTheory Filter StatisticalMechanics
open Letter (Word)
open scoped Classical Function

variable {A E D : Type} [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [MeasurableSpace D] {μ : Measure E} {ρ : Measure D}
    {z : E → Site → A} {y : D → Site → A} {F : E → ℝ} {G : D → ℝ}

theorem integral_words (hz : Measurable z) (hf : Integrable F μ)
    (N : ℕ) (V : Set (Word A N)) :
    (∫ e in (word N z) ⁻¹' V, F e ∂μ) =
      ∑ v : V, ∫ e in {e | word N z e = v.val}, F e ∂μ := by
  let S (v : V) := {e | word N z e = v.val}
  have he : (word N z) ⁻¹' V = ⋃ v, S v := by
    ext e
    exact ⟨fun h => Set.mem_iUnion.mpr ⟨⟨_,h⟩,rfl⟩,fun h => by
      obtain ⟨v,hv⟩ := Set.mem_iUnion.mp h
      change word N z e ∈ V
      exact (show word N z e = v.val from hv).symm ▸ v.property⟩
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj =>
      hij (Subtype.ext ((show _ = i.val from hi).symm.trans hj))
  rw [he]
  exact integral_iUnion_fintype
    (fun v => word_measurable N hz (measurableSet_singleton v.val)) hd (fun _ => hf.integrableOn)

theorem alignment (hz : Measurable z) (hy : Measurable y) (hf : Integrable F μ)
    (hg : Integrable G ρ)
    (h : ∀ᶠ N in atTop, ∀ v : Word A N,
      (∫ e in {e | word N z e = v}, F e ∂μ) = ∫ d in {d | word N y d = v}, G d ∂ρ) :
    ∀ s, MeasurableSet s →
      (∫ e in z ⁻¹' s, F e ∂μ) = ∫ d in y ⁻¹' s, G d ∂ρ := by
  have hc : ∀ s ∈ measurableCylinders (fun _ : Site => A),
      (∫ e in z ⁻¹' s, F e ∂μ) = ∫ d in y ⁻¹' s, G d ∂ρ := by
    intro s hs
    obtain ⟨S,U,_,rfl⟩ := (mem_measurableCylinders _).mp hs
    obtain ⟨N,hN,hh⟩ := ((eventually_subset_box S).and h).exists
    let V : Set (Word A N) := {v | (fun i : ↥S => v ⟨i.val,hN i.property⟩) ∈ U}
    refine (integral_words hz hf N V).trans ((Finset.sum_congr rfl fun v _ => hh v.val).trans ?_)
    exact (integral_words hy hg N V).symm
  have hu : (∫ e, F e ∂μ) = ∫ d, G d ∂ρ := by
    simpa only [Set.preimage_univ,setIntegral_univ] using hc _ (univ_mem_measurableCylinders _)
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => (∫ e in z ⁻¹' s, F e ∂μ) = ∫ d in y ⁻¹' s, G d ∂ρ)
    (s := measurableCylinders (fun _ : Site => A)) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (by simp) hc ?_ ?_
  · intro s hs he
    rw [Set.preimage_compl,Set.preimage_compl,setIntegral_compl (hz hs) hf,
      setIntegral_compl (hy hs) hg,he,hu]
  · intro s hd hs he
    rw [Set.preimage_iUnion,Set.preimage_iUnion,
      integral_iUnion (fun i => hz (hs i)) (hd.mono fun _ _ h => h.preimage z) hf.integrableOn,
      integral_iUnion (fun i => hy (hs i)) (hd.mono fun _ _ h => h.preimage y) hg.integrableOn]
    exact tsum_congr he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
