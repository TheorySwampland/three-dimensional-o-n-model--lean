module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.CompactSpectrum
public import NonzeroQFT.TranslationOperator

/-! The exact coordinate tube (6) for the common labelled reflection
space. The contractive symbol calculus of the fixed library applies because
the preceding cone bound holds on a dense set of vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open NonzeroQFT Set
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinatePacketTransverse coordinateTubeMargin packetEnergyFourier
    packetEnergyFourierKernel)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.TranslationCalculus (extend)
open scoped InnerProductSpace NNReal

variable {N : ℕ+} {M : MomentFamily N} {i : Fin 3}
  (h : Reflected M (coordinateFieldMirror i))

def realOrbit (g : RealTranslation) := orbit h g.1 g.2

theorem realOrbit_zero (x : h.gram.Space) : realOrbit h 0 x = x := by
  have he : orbitOffset i 0 0 = 0 := by
    apply Subtype.ext
    rw [orbitOffset_val i le_rfl]
    simp
  change h.translate (orbitOffset i 0 0) x = x
  rw [he,h.translate_zero]

theorem realOrbit_add (g k : RealTranslation) :
    realOrbit h (g+k) = realOrbit h g * realOrbit h k := by
  have he : orbitOffset i (g+k).1 (g+k).2 =
      orbitOffset i g.1 g.2 + orbitOffset i k.1 k.2 := by
    apply Subtype.ext
    change _ = (orbitOffset i g.1 g.2).val + (orbitOffset i k.1 k.2).val
    rw [orbitOffset_val i (NNReal.coe_nonneg (g+k).1),orbitOffset_val i (NNReal.coe_nonneg g.1),
      orbitOffset_val i (NNReal.coe_nonneg k.1),Prod.fst_add,Prod.snd_add,NNReal.coe_add,add_smul,map_add]
    abel
  unfold realOrbit orbit
  rw [he,h.translate_mul]

theorem orbit_measure (hr : JointMirrors M) (c : AxisWord N i →₀ ℂ) :
    ∃ σ : FiniteMeasure coordinateSpectralCone,
      σ.toMeasure.real univ = ‖polynomial h c‖^2 ∧ ∀ g k : RealTranslation,
        ⟪realOrbit h g (polynomial h c),realOrbit h k (polynomial h c)⟫_ℂ =
          ∫ q, star (realTranslationSymbol g q) * realTranslationSymbol k q ∂σ.toMeasure := by
  obtain ⟨ρ,hc,hρ⟩ := compact_spectrum h hr c
  let σ : FiniteMeasure coordinateSpectralCone :=
    ⟨ρ.toMeasure.comap Subtype.val,by infer_instance⟩
  have hs : ∀ᵐ q ∂ρ.toMeasure, q ∈ coordinateSpectralCone :=
    mem_of_superset ρ.toMeasure.support_mem_ae hc
  have hm (g k : RealTranslation) :
      ⟪realOrbit h g (polynomial h c),realOrbit h k (polynomial h c)⟫_ℂ =
        ∫ q, star (realTranslationSymbol g q) * realTranslationSymbol k q ∂σ.toMeasure := by
    rw [realOrbit,realOrbit,orbit_gram h _ (NNReal.coe_nonneg g.1) (NNReal.coe_nonneg k.1),hρ _ (by positivity)]
    simp_rw [realTranslationSymbol_gram]
    change (∫ q, packetEnergyFourierKernel _ _ q ∂ρ.toMeasure) =
      ∫ q : coordinateSpectralCone, packetEnergyFourierKernel _ _ q.val
        ∂(ρ.toMeasure.comap Subtype.val)
    rw [integral_subtype_comap isClosed_coordinateSpectralCone.measurableSet,
      Measure.restrict_eq_self_of_ae_mem hs]
  refine ⟨σ,?_,hm⟩
  have he := hm 0 0
  simp only [realOrbit_zero,realTranslationSymbol_zero] at he
  simpa [inner_self_eq_norm_sq,measureReal_def,← Complex.ofReal_pow] using
    congrArg Complex.re he.symm

theorem realOrbit_bound (hr : JointMirrors M) (c : RealTranslation →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (realOrbit h) c‖ ≤
      ‖Finsupp.linearCombination ℂ realTranslationSymbol c‖ := by
  simpa only [Finsupp.linearCombination_apply] using
    translationMultiplier_norm_le _ (dense_compact_words h)
      (realOrbit h) realTranslationSymbol (orbit_measure h hr) c

/-- The time index comes first, followed by the two transverse coordinates
in `Fin.succAbove` order. -/
def tube (z : Fin 3 → ℂ) : h.gram.Space →L[ℂ] h.gram.Space :=
  extend realTranslationSymbol (realOrbit h) (translationSymbolValue z)

theorem tube_contracts (hr : JointMirrors M) (z : Fin 3 → ℂ) : ‖tube h z‖ ≤ 1 :=
  norm_extend_translationSymbolValue_le_one _ (realOrbit_bound h hr) z

theorem tube_real (hr : JointMirrors M) (g : RealTranslation) :
    tube h (realTranslationPoint g) = orbit h g.1 g.2 :=
  extend_translationSymbolValue_real _ (realOrbit_bound h hr) g

theorem tube_add (hr : JointMirrors M) {z w : Fin 3 → ℂ}
    (hz : 0 < coordinateTubeMargin 0 z) (hw : 0 < coordinateTubeMargin 0 w) :
    tube h (z+w) = tube h z * tube h w :=
  extend_translationSymbolValue_add _ (realOrbit_bound h hr) (realOrbit_add h) hz hw

theorem tube_diff :
    DifferentiableOn ℂ (tube h) {z | 0 < coordinateTubeMargin 0 z} :=
  (extend realTranslationSymbol (realOrbit h)).differentiable.comp_differentiableOn
    (differentiableOn_translationSymbolValue_of_mem (fun _ hz => spectralTubeMultiplier_mem_closedSpan hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
