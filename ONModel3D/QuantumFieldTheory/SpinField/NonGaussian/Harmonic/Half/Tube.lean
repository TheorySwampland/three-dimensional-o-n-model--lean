module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Cone
public import NonzeroQFT.TranslationOperator

/-! Apply the common spectral multiplier calculus to the coordinate cone. These contractive translations agree with the real orbit and compose on the tube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half

open Filter MeasureTheory QFTInfra.Foundation Spatial
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror PacketNormal coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror
   coordinate_packetNormal diagonal_packetNormal negativeDiagonal_packetNormal)
open Critical.Rotation (MirrorState localSide)
open Critical.Vacuum (Gram gramForm)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l : ℕ}

open NonzeroQFT Set
open Critical.Rotation (Plane Cross rightPlane coordinate_single spatialTrace support_cone)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinatePacketTransverse packetEnergyFourier)
variable [f.NeBot] (h : Limit.Joint ν η f v)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateTubeMargin packetEnergyFourierKernel)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.TranslationCalculus (extend)
open scoped NNReal

variable (i : Fin 3)

def realOrbit (g : RealTranslation) := orbit h i g.1 g.2

theorem realOrbit_zero (x : Space h i) : realOrbit h i 0 x = x := by
  have he : path i 0 0 = 0 := by
    apply Subtype.ext
    rw [path_val i le_rfl]
    simp
  change translate h (path i 0 0) x = x
  rw [he,translate_zero]

theorem realOrbit_add (g k : RealTranslation) :
    realOrbit h i (g+k) = realOrbit h i g * realOrbit h i k := by
  have he : path i (g+k).1 (g+k).2 =
      path i g.1 g.2 + path i k.1 k.2 := by
    apply Subtype.ext
    change _ = (path i g.1 g.2).val + (path i k.1 k.2).val
    rw [path_val i (NNReal.coe_nonneg (g+k).1),path_val i (NNReal.coe_nonneg g.1),
      path_val i (NNReal.coe_nonneg k.1),Prod.fst_add,Prod.snd_add,NNReal.coe_add,add_smul,map_add]
    abel
  unfold realOrbit orbit
  rw [he,translate_mul]

theorem orbit_measure (c : Side (axis i) →₀ ℂ) :
    ∃ σ : FiniteMeasure coordinateSpectralCone,
      σ.toMeasure.real univ = ‖polynomial h i c‖^2 ∧ ∀ g k : RealTranslation,
        ⟪realOrbit h i g (polynomial h i c),realOrbit h i k (polynomial h i c)⟫_ℂ =
          ∫ q, star (realTranslationSymbol g q) * realTranslationSymbol k q ∂σ.toMeasure := by
  obtain ⟨ρ,hc,hρ⟩ := cone h c
  let σ : FiniteMeasure coordinateSpectralCone :=
    ⟨ρ.toMeasure.comap Subtype.val,by infer_instance⟩
  have hs : ∀ᵐ q ∂ρ.toMeasure, q ∈ coordinateSpectralCone :=
    mem_of_superset ρ.toMeasure.support_mem_ae hc
  have hm (g k : RealTranslation) :
      ⟪realOrbit h i g (polynomial h i c),realOrbit h i k (polynomial h i c)⟫_ℂ =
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

theorem realOrbit_bound (c : RealTranslation →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (realOrbit h i) c‖ ≤
      ‖Finsupp.linearCombination ℂ realTranslationSymbol c‖ := by
  simpa only [Finsupp.linearCombination_apply] using
    translationMultiplier_norm_le _ (dense h i)
      (realOrbit h i) realTranslationSymbol (orbit_measure h i) c

/-- The time index comes first, followed by the two transverse coordinates
in `Fin.succAbove` order. -/
def tube (z : Fin 3 → ℂ) : Space h i →L[ℂ] Space h i :=
  extend realTranslationSymbol (realOrbit h i) (translationSymbolValue z)

theorem tube_contracts (z : Fin 3 → ℂ) : ‖tube h i z‖ ≤ 1 :=
  norm_extend_translationSymbolValue_le_one _ (realOrbit_bound h i) z

theorem tube_real (g : RealTranslation) :
    tube h i (realTranslationPoint g) = orbit h i g.1 g.2 :=
  extend_translationSymbolValue_real _ (realOrbit_bound h i) g

theorem tube_add {z w : Fin 3 → ℂ}
    (hz : 0 < coordinateTubeMargin 0 z) (hw : 0 < coordinateTubeMargin 0 w) :
    tube h i (z+w) = tube h i z * tube h i w :=
  extend_translationSymbolValue_add _ (realOrbit_bound h i) (realOrbit_add h i) hz hw

theorem tube_diff :
    DifferentiableOn ℂ (tube h i) {z | 0 < coordinateTubeMargin 0 z} :=
  (extend realTranslationSymbol (realOrbit h i)).differentiable.comp_differentiableOn
    (differentiableOn_translationSymbolValue_of_mem (fun _ hz => spectralTubeMultiplier_mem_closedSpan hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half
end
