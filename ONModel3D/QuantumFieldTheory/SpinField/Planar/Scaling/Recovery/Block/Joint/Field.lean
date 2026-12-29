module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Pairing

/-! # Conditioning on the entire field

Test the limit against indicators of arbitrary field events.
Project those indicators under the field law and then use the
regional prediction on the coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint

open Critical Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Mesh (field)
open Strong.Magnetic (info info_le)
open Cell (information)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

open NonGaussian (betaChi)
open Block.Unit (Rectangular)

theorem field_projection {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {μ : FieldLaw 2} {G : Ξ → Field 2} {Y : Ξ → ℝ}
    {U : Set (Point 2)}
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (hy : Measurable Y) (hY : ∀ ξ, Y ξ ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ X : Field 2 → ℝ, Measurable X → (∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) →
      (∫ ξ, X (G ξ) * Y ξ ∂ρ) =
        ∫ ξ, (μ.toMeasure[X | info U]) (G ξ) * Y ξ ∂ρ) :
    ρ[Y | MeasurableSpace.comap G inferInstance] =ᵐ[ρ]
      ρ[Y | MeasurableSpace.comap G (info U)] := by
  have ha := (MeasurableSpace.comap_mono (g := G) (info_le U)).trans hG.comap_le
  have hi := (Test.of_mem (ρ := ρ) hy hY).integrable
  have hm := stronglyMeasurable_condExp (μ := ρ) (f := Y)
    (m := MeasurableSpace.comap G (info U))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hG.comap_le hi
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    (hm.mono (MeasurableSpace.comap_mono (info_le U))).aestronglyMeasurable).symm
  intro s hs _
  obtain ⟨E,hE,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  let X := E.indicator (fun _ => (1:ℝ))
  have hx : Measurable X := measurable_const.indicator hE
  have hx' := indicator_mem E
  let Q := μ.toMeasure[X | info U]
  let P := ρ[Y | MeasurableSpace.comap G (info U)]
  have hQ : Measurable[info U] Q := stronglyMeasurable_condExp.measurable
  have hp : Measurable[MeasurableSpace.comap G (info U)] P :=
    stronglyMeasurable_condExp.measurable
  have hv : Measurable[MeasurableSpace.comap G (info U)] (Q ∘ G) := by
    let _ := info U
    exact hQ.comp (comap_measurable G)
  have h₁ := Test.conditional (ρ := ρ) ha hy hY
  have h₃ := (Test.conditional (info_le U) hx hx').pull
    (show MeasurePreserving G ρ μ.toMeasure from ⟨hG,hg⟩)
  have hl (T : Ξ → ℝ) : (∫ ξ in G ⁻¹' E, T ξ ∂ρ) = ∫ ξ, X (G ξ) * T ξ ∂ρ := by
    rw [← integral_indicator (hG hE)]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    by_cases hξ : G ξ ∈ E
    · rw [Set.indicator_of_mem (show ξ ∈ G ⁻¹' E from hξ)]
      simp [X,hξ]
    rw [Set.indicator_of_notMem (show ξ ∉ G ⁻¹' E from hξ)]
    simp [X,hξ]
  rw [hl,hl,ht X hx hx']
  have eq (T : Ξ → ℝ) (hT : Test ρ T)
      (hT' : Measurable[MeasurableSpace.comap G (info U)] T) :
      (∫ ξ, X (G ξ) * T ξ ∂ρ) = ∫ ξ, Q (G ξ) * T ξ ∂ρ := by
    have hf : ∃ V : Field 2 → ℝ, Measurable[info U] V ∧ T = V ∘ G := by
      let _ := info U
      exact hT'.exists_eq_measurable_comp
    obtain ⟨V,hV,rfl⟩ := hf
    have hmV := hV.mono (info_le U) le_rfl
    have hV' : Test μ.toMeasure V := by
      refine ⟨hmV,?_⟩
      rw [← hg]
      exact (ae_map_iff hG.aemeasurable (measurableSet_Icc.preimage hmV)).mpr hT.mem
    have eq' (F : Field 2 → ℝ) (hf : Measurable F) :
        (∫ ξ, F (G ξ) * (V ∘ G) ξ ∂ρ) = ∫ ω, F ω * V ω ∂μ.toMeasure := by
      rw [← hg]
      exact (integral_map hG.aemeasurable (hf.mul hmV).aestronglyMeasurable).symm
    rw [eq' _ hx,eq' _ (hQ.mono (info_le U) le_rfl)]
    exact project_pair (info_le U) (Test.of_mem hx hx') hV' hV
  refine (eq P h₁ hp).trans ?_
  simp_rw [mul_comm]
  exact (project_pair ha (Test.of_mem hy hY) h₃ hv).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint
end
