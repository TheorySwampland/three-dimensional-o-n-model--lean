module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Reference
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Log
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Measures

/-! A cross-entropy bound for the two-row law using the reference density
from the comparison measure, os/vector/surface.md, lines 12–40. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory Prism Separation

variable {N : ℕ+} {k : Fin 3} {B : Finset Site} {t s : ℤ} {E : ℝ}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem pair_log_le (h : PairUpper k B t s μ ν E) {K : Pattern N B × Pattern N B → ℝ}
    (hk : Continuous K) (hp : ∀ z, 0 < K z)
    (hi : ∀ x, (∫ y, K (x,y) ∂reference N B) = 1) :
    ∃ R : Pattern N B → ℝ, Continuous R ∧ (∀ y, 0 < R y) ∧ (∫ y, R y ∂reference N B) = 1 ∧
      (∫ σ, Real.log (K (rowAt k B t σ, rowAt k B s σ)) ∂μ.toMeasure) ≤
        (∫ σ, Real.log (R (rowAt k B s σ)) ∂μ.toMeasure) + E := by
  obtain ⟨R, hr, hpos, hn, he⟩ :=
    exists_reference (reference N B) (rowLaw B ν).toMeasure hk hp hi
  refine ⟨R, hr, hpos, hn, log_ratio_le μ.toMeasure
    (hk.comp ((continuous_rowAt k B t).prodMk (continuous_rowAt k B s)))
    (hr.comp (continuous_rowAt k B s)) (fun σ => hp _) (fun σ => hpos _) ?_⟩
  have hc : Continuous (fun z => K z / R z.2) :=
    hk.div (hr.comp continuous_snd) fun z => (hpos z.2).ne'
  have hu := h ⟨_, hc⟩ fun z => (div_pos (hp z) (hpos z.2)).le
  simpa only [ContinuousMap.coe_mk, he, mul_one, Function.comp_apply] using hu

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
