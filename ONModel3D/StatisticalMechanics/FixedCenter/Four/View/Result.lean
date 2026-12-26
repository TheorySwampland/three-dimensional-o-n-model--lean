module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.View.Conditional
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection.Image
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Film.Shot

/-! The untouched joint law has exactly the two independent angular graphs at fixed record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.View

open Finset MeasureTheory PhaseDiagram Moderate
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ}

open Large.Plane (place place_other)
open Four.Stream
open Four.Normal (parts)
variable (G : Graph N V E) {s : ℝ}


open scoped ENNReal

variable [Fintype V] [Fintype E]

theorem integral (hs : 0 < s) (F : Profile N V E → (Table V E → Circle) → ℝ≥0∞)
    (hf : Measurable (Function.uncurry F)) :
    (∫⁻ x, F (record G s x) (phase G s x) ∂G.snap s) =
      ∫⁻ z, ENNReal.ofReal (joint G s z.1 z.2) * F (clear G z.1) z.2
        ∂(Stream.radial N V E).prod (XY.product (Table V E)) :=
  integral_of G hs (Projection.shot_preserving G)
    ((Projection.ae_positive N V E).and (Projection.ae_A_profile G))
    (Film.sceneDensity_shot G hs) F hf

theorem disintegrate (hs : 0 < s) (F : Profile N V E → (Table V E → Circle) → ℝ≥0∞)
    (hf : Measurable (Function.uncurry F)) :
    (∫⁻ x, F (record G s x) (phase G s x) ∂G.snap s) =
      ∫⁻ p, ENNReal.ofReal (G.rho s p * XY.partition (Word.graph G) (Word.rates G s p) 1) *
        ∫⁻ θ, F (clear G p) θ ∂angles G s p ∂Stream.radial N V E := by
  rw [integral G hs F hf,lintegral_prod]
  · exact lintegral_congr fun p => integrate G hs p (F (clear G p))
  · exact (((continuous_joint G s).measurable.ennreal_ofReal).mul
      (hf.comp (((continuous_clear G).measurable.comp measurable_fst).prodMk
        measurable_snd))).aemeasurable

theorem projects (hs : 0 < s) :
    Word.Projects (G.snap s) (record G s) (phase G s) (Word.graph G) (Word.rates G s) where
  record := (continuous_record G s).measurable
  angle := measurable_phase G s
  rate := (continuous_rates G s).measurable
  nonneg := ae_of_all _ (nonneg G hs)
  integral F hf := by
    let M := fun p => ∫⁻ θ, F p θ ∂angles G s p
    have hm : Measurable M := measurable_integral G s hf
    rw [disintegrate G hs F hf]
    change _ = ∫⁻ x, M (record G s x) ∂G.snap s
    rw [disintegrate G hs (fun p _ => M p) (hm.comp measurable_fst)]
    refine lintegral_congr fun p => ?_
    have h : IsProbabilityMeasure (angles G s p) := Word.probability_law _ _
    simp only [lintegral_const,measure_univ,mul_one,M,angles,rates_clear]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.View
end
