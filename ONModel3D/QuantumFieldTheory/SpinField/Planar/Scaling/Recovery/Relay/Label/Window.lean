module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Pair
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! At a fixed mesh all pairs of disjoint finite spin records have an
integrable joint likelihood, even when there is no spatial gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Finset Filter MeasureTheory StatisticalMechanics NonGaussian
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Recovery.Block.Compact (Joint)
open Cell (information)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {A B : Finset Site}

theorem finite_window_joint (hν : IsFreeBoundaryState betaChi ν) (h : Disjoint A B) :
    ∃ K, Joint ν.toMeasure (information (A : Set Site)) (information (B : Set Site)) K := by
  let R := Prod.map (read (N := 2) A) (read (N := 2) B)
  let K := Layer.ratio ν h ∘ R
  have hRa : Measurable[information (A : Set Site)] (read (N := 2) A) := comap_measurable _
  have hRb : Measurable[information (B : Set Site)] (read (N := 2) B) := comap_measurable _
  have hRc : Continuous R := (continuous_read A).prodMap (continuous_read B)
  have hKc : Continuous K := (Layer.continuous_ratio ν h).comp hRc
  have hKp (q) : 0 ≤ Layer.ratio ν h q := by
    apply div_nonneg
    · exact windowDensity_nonneg ..
    exact mul_nonneg (windowDensity_nonneg ..) (windowDensity_nonneg ..)
  refine ⟨K,⟨(Layer.continuous_ratio ν h).measurable.comp (hRa.prodMap hRb),
    hKc.integrable_of_hasCompactSupport (.of_compactSpace _),fun q => hKp (R q),?_⟩⟩
  intro F hF _
  have hC : MeasurableSpace.comap R inferInstance =
      (information (A : Set Site)).prod (information (B : Set Site)) := by
    change (((inferInstance : MeasurableSpace (Pattern 2 A)).prod
      (inferInstance : MeasurableSpace (Pattern 2 B))).comap R) = _
    simp only [MeasurableSpace.prod,MeasurableSpace.comap_sup,MeasurableSpace.comap_comp]
    rfl
  rw [← hC] at hF
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw 2)
  let σ₀ : Ω := fun _ => s
  let f (p : Pattern 2 A × Pattern 2 B) := F (fillRegion A σ₀ p.1,fillRegion B σ₀ p.2)
  have hm : Measurable F := hF.mono hRc.measurable.comap_le le_rfl
  have hf : Measurable f := hm.comp (((continuous_fill A σ₀).prodMap (continuous_fill B σ₀)).measurable)
  have hread (S : Finset Site) (p : Pattern 2 S) : read S (fillRegion S σ₀ p) = p := by
    funext x
    simp [LayerBridge.Exterior.read,fillRegion,x.property]
  have he (q : Ω × Ω) : F q = f (R q) := by
    apply hF.stronglyMeasurable.factorsThrough
    change R q = R (fillRegion A σ₀ (read A q.1),fillRegion B σ₀ (read B q.2))
    simp [R,Prod.map_apply,hread]
    rfl
  calc
    _ = ∫ p, f p ∂Layer.pair ν A B := by
      rw [Layer.pair,integral_map
        ((continuous_read A).measurable.prodMk (continuous_read B).measurable).aemeasurable
          hf.aestronglyMeasurable]
      exact integral_congr_ae (.of_forall fun σ => he (σ,σ))
    _ = ∫ p, Layer.ratio ν h p * f p ∂(Layer.pair ν A B).fst.prod (Layer.pair ν A B).snd := by
      conv_lhs => rw [Layer.likelihood hν h]
      rw [integral_withDensity_eq_integral_toReal_smul (Layer.continuous_ratio ν h).measurable.ennreal_ofReal
        (by simp) f]
      apply integral_congr_ae
      exact .of_forall fun p => by
        change (ENNReal.ofReal (Layer.ratio ν h p)).toReal • f p = Layer.ratio ν h p * f p
        rw [ENNReal.toReal_ofReal (hKp p),smul_eq_mul]
    _ = _ := by
      rw [Layer.pair_fst,Layer.pair_snd,Measure.map_prod_map _ _
        (continuous_read A).measurable (continuous_read B).measurable]
      have hmf : Measurable (fun p => Layer.ratio ν h p * f p) :=
        (Layer.continuous_ratio ν h).measurable.mul hf
      rw [integral_map hRc.measurable.aemeasurable hmf.aestronglyMeasurable]
      exact integral_congr_ae (.of_forall fun q => congrArg ((Layer.ratio ν h (R q)) * ·) (he q).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
