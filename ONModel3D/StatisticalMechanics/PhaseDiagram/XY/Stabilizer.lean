module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Plus
public import ONModel3D.StatisticalMechanics.PhaseDiagram.OrbitClassification

/-! An aligned boundary is invariant under every orthogonal symmetry
fixing its axis. For positive magnetization this is the full stabilizer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

theorem rotate_updateLaw {N : ℕ+} (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    rotateLaw U (updateLaw β Λ σ) = updateLaw β Λ (rotateConfig U σ) := by
  apply ext_of_observe
  intro S F
  let G := (observe F).comp ⟨rotateConfig U,(rotateConfig U).continuous⟩
  rw [rotateLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig U).measurable.aemeasurable (observe F).continuous.aestronglyMeasurable,
    integral_updateLaw,rotate_resample]
  exact integral_updateLaw _ _ _ G

namespace XY

variable {β : ℝ} {U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2}

theorem rotate_plusLaw (hU : U axis.val = axis.val) (β : ℝ) (Λ : Finset Site) :
    rotateLaw U (plusLaw β Λ) = plusLaw β Λ := by
  have h : rotateConfig U aligned = aligned := funext fun _ => Subtype.ext hU
  rw [plusLaw,rotate_updateLaw,h]

theorem rotate_plusState (hβ : 0 ≤ β) (hU : U axis.val = axis.val) :
    rotateLaw U (plusState β) = plusState β := by
  have ht := tendsto_plusLaw hβ eventually_subset_box
  exact tendsto_nhds_unique (((continuous_rotateLaw U).tendsto _).comp ht)
    (ht.congr' (Eventually.of_forall fun r => (rotate_plusLaw hU β (box r)).symm))

theorem stabilizer_plus_of_ordered (hβ : 0 ≤ β) (hm : 0 < spontaneousMagnetization 2 β) :
    StabilizerInvariant (plusState β) := by
  intro V hV
  rw [plus_mean hβ,map_smul] at hV
  apply rotate_plusState hβ
  exact (inv_smul_smul₀ hm.ne' _).symm.trans (congrArg ((spontaneousMagnetization 2 β)⁻¹ • ·) hV |>.trans (inv_smul_smul₀ hm.ne' _))

theorem stabilizer_plus_iff (hβ : 0 ≤ β) :
    StabilizerInvariant (plusState β) ↔
      (spontaneousMagnetization 2 β = 0 → IsIsotropic (plusState β)) := by
  constructor
  · intro h hz V
    exact h V (by rw [plus_mean hβ,hz,zero_smul,map_zero])
  · intro h
    rcases (spontaneousMagnetization_mem_Icc 2 β).1.eq_or_lt with hz | hm
    · exact fun V _ => h hz.symm V
    · exact stabilizer_plus_of_ordered hβ hm

theorem classification_iff_average (hβ : 0 ≤ β) :
    (∃ phase : MagnetizationSphere 2 β → ProbabilityMeasure (SpinConfiguration 2),
      ClassifiesPhases β phase) ↔
      UniqueIsotropic 2 β ∧ (spontaneousMagnetization 2 β = 0 → IsIsotropic (plusState β)) := by
  rw [classification_iff_reference (plus_ergodic hβ),stabilizer_plus_iff hβ,
    and_iff_left (plus_pure hβ)]

theorem classification_iff_of_ordered (hβ : 0 ≤ β) (hm : 0 < spontaneousMagnetization 2 β) :
    (∃ phase : MagnetizationSphere 2 β → ProbabilityMeasure (SpinConfiguration 2),
      ClassifiesPhases β phase) ↔ UniqueIsotropic 2 β :=
  classification_iff_unique_isotropic_of_pure (plus_ergodic hβ) (plus_pure hβ)
    (stabilizer_plus_of_ordered hβ hm)

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
