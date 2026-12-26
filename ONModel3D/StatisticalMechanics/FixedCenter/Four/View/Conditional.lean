module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.View.Angle

/-! Comparison of nonnegative integrals before and after angular replacement. -/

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

/-- Apply a radial substitution followed by the two angular tables.
This statement covers arbitrary nonnegative measurable tests. -/
theorem integral_of (hs : 0 < s)
    (hp : MeasurePreserving (Function.uncurry G.shot)
      ((Stream.radial N V E).prod (XY.product (Table V E))) ((Stream.reference N V E).prod volume))
    (hr : ∀ᵐ p ∂Stream.radial N V E, Regular G p)
    (hd : ∀ p θ, G.sceneDensity s (G.shot p θ) = joint G s p θ)
    (F : Profile N V E → (Table V E → Circle) → ℝ≥0∞)
    (hf : Measurable (Function.uncurry F)) :
    (∫⁻ x, F (record G s x) (phase G s x) ∂G.snap s) =
      ∫⁻ z, ENNReal.ofReal (joint G s z.1 z.2) * F (clear G z.1) z.2
        ∂(Stream.radial N V E).prod (XY.product (Table V E)) := by
  let f (x : Scene N V E) := F (clear G (Graph.visible x)) (raw G x)
  have hm : Measurable f := by
    have hc : Continuous (Graph.visible (N := N) (V := V) (E := E)) := by
      unfold Graph.visible
      fun_prop
    exact hf.comp (((continuous_clear G).comp hc).measurable.prodMk (measurable_raw G))
  have hc := (Convert.continuous_sceneDensity G s).measurable.ennreal_ofReal
  refine ((Convert.scatter_preserving G hs).lintegral_comp hm).trans ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hc hm]
  refine (hp.lintegral_comp (hc.mul hm)).symm.trans ?_
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr] with z hz
  change ENNReal.ofReal (G.sceneDensity s (G.shot z.1 z.2)) *
    F (clear G (Graph.visible (G.shot z.1 z.2))) (raw G (G.shot z.1 z.2)) = _
  rw [hd,clear_shot G hz.1,raw_shot G hz]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.View
end
