module

public import ONModel3D.StatisticalMechanics.Cylinder.Quadratic.Surface
import ONModel3D.StatisticalMechanics.Prism.Adjacent
import Mathlib.Tactic

/-! Average translates over the test cube. Its boundary is negligible
compared with its volume, even when the underlying laws vary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic

open Filter MeasureTheory
open Typical (cube cube_card)
open scoped ENNReal Topology

variable {N : ℕ+} {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration N)}

def cubeLaw (hn : 1 ≤ n) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    ProbabilityMeasure (SpinConfiguration N) :=
  ⟨((n ^ 3 : ℕ) : ℝ≥0∞)⁻¹ • ∑ x ∈ cube n, (translate x ν).toMeasure, by
    constructor
    rw [smul_apply, smul_eq_mul, sum_apply]
    simp only [measure_univ, Finset.sum_const, cube_card, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)⟩

theorem integral_cubeLaw (hn : 1 ≤ n) (ν : ProbabilityMeasure (SpinConfiguration N))
    {F : SpinConfiguration N → ℝ} (hc : Continuous F) :
    (∫ σ, F σ ∂(cubeLaw hn ν).toMeasure) =
      (∑ x ∈ cube n, ∫ σ, F σ ∂(translate x ν).toMeasure) / (n:ℝ)^3 := by
  change (∫ σ, F σ ∂(((n ^ 3 : ℕ) : ℝ≥0∞)⁻¹ • ∑ x ∈ cube n, (translate x ν).toMeasure)) = _
  rw [integral_smul_measure, integral_finsetSum_measure
    (fun _ _ => hc.integrable_of_hasCompactSupport (.of_compactSpace _)),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem boundary (hn : 1 ≤ n) (ν : ProbabilityMeasure (SpinConfiguration N))
    (k : Fin 3) (F : C(SpinConfiguration N, ℝ)) :
    ‖(∫ σ, F σ ∂(translate (Pi.single k 1) (cubeLaw hn ν)).toMeasure) -
      ∫ σ, F σ ∂(cubeLaw hn ν).toMeasure‖ ≤ 14 * ‖F‖ / (n:ℝ) := by
  rw [integral_translate _ _ F.continuous,
    integral_cubeLaw hn ν (F := fun σ => F (StatisticalMechanics.shift (Pi.single k 1) σ))
      (F.continuous.comp (continuous_shift _)), integral_cubeLaw hn ν F.continuous, ← sub_div,
    norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^3)]
  simp_rw [← integral_translate _ _ F.continuous, translate_add]
  refine (div_le_div_of_nonneg_right (surface_shift hn (norm_nonneg F)
    (f := fun x => ∫ σ, F σ ∂(translate x ν).toMeasure) (fun _ => integral_bound _ F) k)
    (by positivity : 0 ≤ (n:ℝ)^3)).trans_eq ?_
  field_simp

theorem stationary {ι : Type*} {l : Filter ι} [l.NeBot] {r : ι → ℕ}
    {u : ι → ProbabilityMeasure (SpinConfiguration N)}
    (hr : ∀ i, 1 ≤ r i) (ht : Tendsto r l atTop)
    (hu : Tendsto (fun i => cubeLaw (hr i) (u i)) l (𝓝 ν)) : IsTranslationInvariant ν := by
  apply Prism.translationInvariant_of_steps
  intro k
  apply ext_of_observe
  intro S F
  apply sub_eq_zero.mp
  have hv := ((continuous_translate (Pi.single k 1)).tendsto ν).comp hu
  refine tendsto_nhds_unique ((tendsto_iff_observe.mp hv S F).sub
    (tendsto_iff_observe.mp hu S F)) ?_
  exact squeeze_zero_norm (fun i => boundary (hr i) (u i) k (observe F))
    ((tendsto_const_div_atTop_nhds_zero_nat _).comp ht)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic
end
