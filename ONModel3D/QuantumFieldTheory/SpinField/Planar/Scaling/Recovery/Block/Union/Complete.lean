module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.L2Space

/-! A countable family of compact magnetic windows separates all
tempered spin fields. Choosing a version of each reading therefore
suffices for every square-integrable field observation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union

open MeasureTheory Set
open Strong.Magnetic (Window info)
open QFTInfra.Foundation
open OrderedPhase (field_sigmaCompactSpace)

theorem probes_full :
    ∃ I : Set (Window Set.univ), I.Countable ∧
      Function.Injective (fun ω : Field 2 => fun i : I => ω i.val.val) := by
  obtain ⟨I,hI,he⟩ := Block.probes Set.univ
  refine ⟨I,hI,fun ω η h => ?_⟩
  have hh := he ω η fun f hf => congrFun h ⟨f,hf⟩
  ext f
  refine SchwartzMap.dense_hasCompactSupport.induction (P := fun g : SpinTest 2 => ω g = η g)
    ?_ (isClosed_eq ω.continuous η.continuous) f
  exact fun g hg => hh ⟨g,hg,subset_univ _⟩

theorem observe {I : Set (Window Set.univ)} (hI : I.Countable)
    (he : Function.Injective (fun ω : Field 2 => fun i : I => ω i.val.val))
    {X : Field 2 → ℝ} (hX : Measurable X) :
    ∃ q : (I → ℝ) → ℝ, Measurable q ∧
      X = q ∘ (fun ω : Field 2 => fun i : I => ω i.val.val) := by
  let := hI.to_subtype
  let read (ω : Field 2) (i : I) := ω i.val.val
  have hc : Continuous read := continuous_pi fun i => continuous_eval_const i.val.val
  have hm : (inferInstance : MeasurableSpace (Field 2)) ≤
      MeasurableSpace.comap read inferInstance := by
    rw [BorelSpace.measurable_eq (α := Field 2),borel_eq_generateFrom_isClosed]
    apply MeasurableSpace.generateFrom_le
    intro A hA
    have hs := (field_sigmaCompactSpace 2).isSigmaCompact_univ.of_isClosed_subset
      (show IsClosed A from hA) (subset_univ _)
    refine ⟨read '' A,?_,he.preimage_image A⟩
    obtain ⟨K,hK,hcov⟩ := hs.image hc
    rw [← hcov]
    exact MeasurableSet.iUnion fun k => (hK k).measurableSet
  exact (hX.mono hm le_rfl).exists_eq_measurable_comp

theorem complete {U : Set (Point 2)} {μ : FieldLaw 2} {X : Field 2 → ℝ}
    (he : ∀ f : SpinTest 2, HasCompactSupport ⇑f → ∃ Y : Field 2 → ℝ,
      Measurable[info U ⊔ info (closure U)ᶜ] Y ∧ (fun ω : Field 2 => ω f) =ᵐ[μ.toMeasure] Y)
    (hX : MemLp X 2 μ.toMeasure) :
    ∃ Y : Field 2 → ℝ, Measurable[info U ⊔ info (closure U)ᶜ] Y ∧ X =ᵐ[μ.toMeasure] Y := by
  obtain ⟨I,hI,hi⟩ := probes_full
  let := hI.to_subtype
  choose Z hm hz using fun i : I => he i.val.val i.val.property.1
  obtain ⟨q,hq,heq⟩ := observe hI hi hX.aestronglyMeasurable.measurable_mk
  refine ⟨fun ω => q (fun i => Z i ω),?_,hX.aestronglyMeasurable.ae_eq_mk.trans ?_⟩
  · let _ : MeasurableSpace (Field 2) := info U ⊔ info (closure U)ᶜ
    exact hq.comp (Measurable.of_eval hm)
  rw [heq]
  filter_upwards [ae_all_iff.mpr hz] with ω hω
  exact congrArg q (funext hω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union
