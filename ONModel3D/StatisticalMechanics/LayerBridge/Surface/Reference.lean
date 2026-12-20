module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A positive reference density for a normalized middle-layer kernel,
os/vector/surface.md, lines 12–40. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X]

theorem exists_reference (ρ Q : Measure X) [IsProbabilityMeasure ρ] [IsProbabilityMeasure Q]
    {K : X × X → ℝ} (hk : Continuous K) (hp : ∀ z, 0 < K z)
    (hi : ∀ x, (∫ y, K (x,y) ∂ρ) = 1) :
    ∃ R : X → ℝ, Continuous R ∧ (∀ y, 0 < R y) ∧ (∫ y, R y ∂ρ) = 1 ∧
      (∫ z, K z / R z.2 ∂Q.prod Q) = 1 := by
  let R (y : X) := ∫ x, K (x,y) ∂Q
  have hr : Continuous R := continuousOn_univ.mp
    (continuousOn_integral_of_compact_support (f := fun y x => K (x,y)) isCompact_univ
      (hk.comp continuous_swap).continuousOn (fun _ x _ hx => (hx (Set.mem_univ x)).elim))
  have hpos (y : X) : 0 < R y := by
    have hc : Continuous (fun x => K (x,y)) := hk.comp (continuous_id.prodMk continuous_const)
    unfold R
    rw [integral_pos_iff_support_of_nonneg (fun x => (hp (x,y)).le)
        (hc.integrable_of_hasCompactSupport (.of_compactSpace _)),
      Set.eq_univ_of_forall (s := Function.support (fun x => K (x,y)))
        (fun x => (hp (x,y)).ne'), measure_univ]
    exact zero_lt_one
  refine ⟨R, hr, hpos, ?_, ?_⟩
  · have hK : Integrable K (Q.prod ρ) := hk.integrable_of_hasCompactSupport (.of_compactSpace _)
    unfold R
    rw [← integral_prod_symm K hK, integral_prod K hK]
    simp [hi]
  · have hc : Continuous (fun z => K z / R z.2) :=
      hk.div (hr.comp continuous_snd) fun z => (hpos z.2).ne'
    rw [integral_prod_symm _ (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
    have h1 (y : X) : (∫ x, K (x,y) / R y ∂Q) = 1 := by
      rw [integral_div]
      exact div_self (hpos y).ne'
    simp [h1]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
