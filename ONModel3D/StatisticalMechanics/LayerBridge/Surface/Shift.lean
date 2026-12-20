module

public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Row
public import ONModel3D.StatisticalMechanics.Prism.Bonds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Translation of sections of one configuration and of two independent
configurations in os/vector/surface.md, lines 12–40, equation (2). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory LayerChain Prism Separation

variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem integral_row (ht : IsTranslationInvariant μ) (k : Fin 3) (B : Finset Site)
    (t : ℤ) (F : C(Pattern N B,ℝ)) :
    (∫ σ, F (rowAt k B t σ) ∂μ.toMeasure) = ∫ x, F x ∂(rowLaw B μ).toMeasure := by
  have hc : Continuous (fun σ : SpinConfiguration N => F (shiftRead B 0 σ)) :=
    F.continuous.comp (continuous_shiftRead _ _)
  have he := integral_translate (Pi.single k t) μ hc
  rw [(translationInvariant_iff _).mp ht] at he
  simp only [shiftRead_shift, zero_add] at he
  simp only [shiftRead_zero] at he
  exact he.symm.trans (integral_rowLaw B μ F).symm

theorem integral_pair_shift (ht : IsTranslationInvariant μ) (k : Fin 3) (B : Finset Site)
    (t u s : ℤ) (F : C(Pattern N B × Pattern N B,ℝ)) :
    (∫ σ, F (rowAt k B (t+s) σ, rowAt k B (u+s) σ) ∂μ.toMeasure) =
      ∫ σ, F (rowAt k B t σ, rowAt k B u σ) ∂μ.toMeasure := by
  have hc : Continuous fun σ : SpinConfiguration N => F (rowAt k B t σ, rowAt k B u σ) :=
    F.continuous.comp ((continuous_rowAt _ _ _).prodMk (continuous_rowAt _ _ _))
  have he := integral_translate (Pi.single k s) μ hc
  rw [(translationInvariant_iff _).mp ht] at he
  simpa only [rowAt, shiftRead_shift, ← Pi.single_add] using he.symm

theorem integral_pair_independent (ht : IsTranslationInvariant μ) (k : Fin 3) (B : Finset Site)
    (t u : ℤ) (F : C(Pattern N B × Pattern N B,ℝ)) :
    (∫ σ, ∫ τ, F (rowAt k B t σ, rowAt k B u τ) ∂μ.toMeasure ∂μ.toMeasure) =
      ∫ x, ∫ y, F (x,y) ∂(rowLaw B μ).toMeasure ∂(rowLaw B μ).toMeasure := by
  let G : C(Pattern N B,ℝ) := ⟨fun x => ∫ y, F (x,y) ∂(rowLaw B μ).toMeasure, by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := (rowLaw B μ).toMeasure)
        (f := fun x y => F (x,y)) F.continuous isCompact_univ⟩
  refine Eq.trans ?_ (integral_row ht k B t G)
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  exact integral_row ht k B u ⟨fun y => F (rowAt k B t σ,y),
    F.continuous.comp (continuous_const.prodMk continuous_id')⟩

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
