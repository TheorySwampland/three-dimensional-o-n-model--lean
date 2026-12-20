module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Empirical
public import ONModel3D.StatisticalMechanics.Lateral.Bound
import ONModel3D.StatisticalMechanics.LayerChain.Interior
import Mathlib.Tactic.Ring

/-! Uniform subarea bounds on translated antisymmetric responses,
os/vector/surface.md, lines 66–88, equation (5). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter MeasureTheory Lateral

variable {N : ℕ+} {β : ℝ}

theorem sparse_uniform {ρ : ProbabilityMeasure (SpinConfiguration N)} (hβ : 0 ≤ β)
    (hu : ∀ ν, IsTranslationInvariant ν → IsGibbsState β ν → ν = ρ)
    (hg : IsGibbsState β ρ)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∀ μ : State N β,
      entropy β (box L) μ.val ρ ≤ ε * (L : ℝ)^2)
    {k : Fin 3} {S : Finset Site} (hS : ∀ y ∈ S, y k = 0)
    (a d : C(Pattern N S,ℝ)) (x : Site) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ μ : State N β,
      (∑ y ∈ box L, response (translate y μ.val) (probe β k a d) x ^ 2) ≤ δ * (L : ℝ)^2 := by
  obtain ⟨K,hK,hb⟩ := probe_bound hβ hu hg hS a d
  let ε := δ / (9 * K + 1)
  have hp : 0 < 9 * K + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hp
  have he' : 9 * K * ε ≤ δ := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le).trans_eq ?_
    exact mul_div_cancel₀ δ hp.ne'
  have hd : Tendsto (fun L : ℕ => 2 * L + 1) atTop atTop :=
    tendsto_atTop_mono (fun L => by change L ≤ 2 * L + 1; omega) tendsto_id
  filter_upwards [LayerChain.eventually_interior (window k S), eventually_gt_atTop 0,
    hd.eventually (he ε hε)] with L hV hL hE μ
  have hm : ((2 * L + 1 : ℕ) : ℝ) ≤ 3 * (L : ℝ) := by
    exact_mod_cast (show 2 * L + 1 ≤ 3 * L by omega)
  have hs := hb (translate x μ.val) (gibbs_translate μ.property x) _ _ hV
  simp only [response_translate, add_comm x] at hs
  simp only [response_translate]
  refine hs.trans ((mul_le_mul_of_nonneg_left (hE (moved x μ)) hK).trans ?_)
  calc
    _ ≤ K * (ε * (3 * (L : ℝ))^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2) hε.le) hK
    _ = 9 * K * ε * (L : ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he' (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
