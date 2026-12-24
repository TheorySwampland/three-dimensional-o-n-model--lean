module

public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Quasi
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integration by parts under the rotation of one spin, for functions which are
only Lipschitz along the rotation. The factor of the density is the sum of the
oriented products with the neighbouring spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory
open Color
open Mark (Axes)
open Directional (adjacent card_adjacent)
open Walk (twistWeight measurable_swirlAt)
open scoped InnerProductSpace Topology ENNReal

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {x : Site}
  {F V Φ : SpinConfiguration N → ℝ} {A B C : ℝ}

/-- The logarithmic derivative of the density under the rotation of the spin at x. -/
def recoil (β : ℝ) (E : Axes N) (x : Site) (σ : SpinConfiguration N) : ℝ :=
  β * ∑ y ∈ adjacent x, twirl E x y σ

/-- The product with the neighbouring spins in the plane of the axes. -/
def chord (β : ℝ) (E : Axes N) (x : Site) (σ : SpinConfiguration N) : ℝ :=
  β * ∑ y ∈ adjacent x, (⟪E.p, (σ x).val⟫_ℝ * ⟪E.p, (σ y).val⟫_ℝ +
    ⟪E.q, (σ x).val⟫_ℝ * ⟪E.q, (σ y).val⟫_ℝ)

theorem twistWeight_eq (β : ℝ) (E : Axes N) (x : Site) (t : ℝ) (σ : SpinConfiguration N) :
    twistWeight β E x t σ = (Real.cos t - 1) * chord β E x σ - Real.sin t * recoil β E x σ := by
  suffices h : ∑ y ∈ adjacent x, ⟪(swirl E (-t) (σ x)).val - (σ x).val, (σ y).val⟫_ℝ =
      (Real.cos t - 1) * ∑ y ∈ adjacent x, (⟪E.p, (σ x).val⟫_ℝ * ⟪E.p, (σ y).val⟫_ℝ +
        ⟪E.q, (σ x).val⟫_ℝ * ⟪E.q, (σ y).val⟫_ℝ) -
          Real.sin t * ∑ y ∈ adjacent x, twirl E x y σ by
    rw [twistWeight, h, chord, recoil]
    ring
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h : (swirl E (-t) (σ x)).val - (σ x).val =
      (⟪E.p, (σ x).val⟫_ℝ * Real.cos (-t) - ⟪E.q, (σ x).val⟫_ℝ * Real.sin (-t) -
        ⟪E.p, (σ x).val⟫_ℝ) • E.p + (⟪E.p, (σ x).val⟫_ℝ * Real.sin (-t) +
          ⟪E.q, (σ x).val⟫_ℝ * Real.cos (-t) - ⟪E.q, (σ x).val⟫_ℝ) • E.q := by
    conv_lhs => rw [← E.join_self (σ x).val]
    simp only [swirl, Axes.join, Axes.base]
    module
  rw [h, inner_add_left, real_inner_smul_left, real_inner_smul_left, Real.cos_neg, Real.sin_neg,
    twirl]
  ring

theorem abs_inner_le_one {v : SpinSpace N} (hv : ‖v‖ = 1) (s : Spin N) : |⟪v, s.val⟫_ℝ| ≤ 1 := by
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [hv, norm_eq_of_mem_sphere, one_mul]

theorem abs_pair_le {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    |a * b| + |c * d| ≤ 2 := by
  rw [abs_mul, abs_mul]
  linarith [(mul_le_of_le_one_left (abs_nonneg b) ha).trans hb,
    (mul_le_of_le_one_left (abs_nonneg d) hc).trans hd]

theorem abs_twirl_le (E : Axes N) (x y : Site) (σ : SpinConfiguration N) : |twirl E x y σ| ≤ 2 :=
  (abs_sub _ _).trans (abs_pair_le (abs_inner_le_one E.norm_p _) (abs_inner_le_one E.norm_q _)
    (abs_inner_le_one E.norm_q _) (abs_inner_le_one E.norm_p _))

theorem abs_neighbor_le {f : Site → ℝ} (h : ∀ y, |f y| ≤ 2) (β : ℝ) (x : Site) :
    |β * ∑ y ∈ adjacent x, f y| ≤ 12 * |β| := by
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg β)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 fun y _ => h y).trans ?_)
  have h1 : ((adjacent x).card : ℝ) ≤ 6 := by exact_mod_cast card_adjacent x
  rw [nsmul_eq_mul]
  linarith

theorem abs_recoil_le (β : ℝ) (E : Axes N) (x : Site) (σ : SpinConfiguration N) :
    |recoil β E x σ| ≤ 12 * |β| := abs_neighbor_le (fun y => abs_twirl_le E x y σ) β x

theorem abs_chord_le (β : ℝ) (E : Axes N) (x : Site) (σ : SpinConfiguration N) :
    |chord β E x σ| ≤ 12 * |β| := abs_neighbor_le (fun _ => (abs_add_le _ _).trans
  (abs_pair_le (abs_inner_le_one E.norm_p _) (abs_inner_le_one E.norm_p _)
    (abs_inner_le_one E.norm_q _) (abs_inner_le_one E.norm_q _))) β x

theorem continuous_twirl (E : Axes N) (x y : Site) : Continuous (twirl E x y) :=
  ((continuous_coordinate_at E.p x).mul (continuous_coordinate_at E.q y)).sub
    ((continuous_coordinate_at E.q x).mul (continuous_coordinate_at E.p y))

theorem continuous_recoil (β : ℝ) (E : Axes N) (x : Site) : Continuous (recoil β E x) :=
  continuous_const.mul (continuous_finsetSum _ fun y _ => continuous_twirl E x y)

theorem continuous_chord (β : ℝ) (E : Axes N) (x : Site) : Continuous (chord β E x) :=
  continuous_const.mul (continuous_finsetSum _ fun y _ =>
    ((continuous_coordinate_at E.p x).mul (continuous_coordinate_at E.p y)).add
      ((continuous_coordinate_at E.q x).mul (continuous_coordinate_at E.q y)))

theorem measurable_twistWeight (β : ℝ) (E : Axes N) (x : Site) (t : ℝ) :
    Measurable (twistWeight β E x t) := by
  rw [funext (twistWeight_eq β E x t)]
  exact ((continuous_const.mul (continuous_chord β E x)).sub
    (continuous_const.mul (continuous_recoil β E x))).measurable

/-- The change of variables under the rotation of one spin, for real functions. -/
theorem integral_swirlAt (hg : IsGibbsState β ν) (E : Axes N) (x : Site) (t : ℝ)
    {K : SpinConfiguration N → ℝ} (hK : Measurable K) : ∫ σ, K (swirlAt E x t σ) ∂ν.toMeasure =
      ∫ σ, Real.exp (twistWeight β E x t σ) * K σ ∂ν.toMeasure := by
  have hm := measurable_swirlAt (N := N) E x t
  have hw : Measurable fun σ => ENNReal.ofReal (Real.exp (twistWeight β E x t σ)) :=
    (Real.measurable_exp.comp (measurable_twistWeight β E x t)).ennreal_ofReal
  have he : ν.toMeasure.map (fun σ => swirlAt E x t σ) =
      ν.toMeasure.withDensity fun σ => ENNReal.ofReal (Real.exp (twistWeight β E x t σ)) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf hm, Walk.lintegral_swirlAt hg E x t hf,
      lintegral_withDensity_eq_lintegral_mul _ hw hf]
    exact lintegral_congr fun σ => mul_comm _ _
  rw [← integral_map hm.aemeasurable hK.aestronglyMeasurable, he,
    integral_withDensity_eq_integral_toReal_smul hw (.of_forall fun σ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

theorem hasDerivAt_weight (β : ℝ) (E : Axes N) (x : Site) (σ : SpinConfiguration N) (t : ℝ) :
    HasDerivAt (fun t => Real.exp (twistWeight β E x t σ)) (Real.exp (twistWeight β E x t σ) *
      (-Real.sin t * chord β E x σ - Real.cos t * recoil β E x σ)) t := by
  simp only [twistWeight_eq]
  exact ((((Real.hasDerivAt_cos t).sub_const 1).mul_const _).sub
    ((Real.hasDerivAt_sin t).mul_const _)).exp

theorem abs_trig_le {s a b c : ℝ} (hs : |s| ≤ 2) (hb : |b| ≤ 2) (ha : |a| ≤ C) (hc : |c| ≤ C) :
    |s * a - b * c| ≤ 4 * C := by
  have hC : 0 ≤ C := (abs_nonneg a).trans ha
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul hs ha (abs_nonneg _) zero_le_two, mul_le_mul hb hc (abs_nonneg _) zero_le_two]

theorem abs_cos_sub_le (t : ℝ) : |Real.cos t - 1| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith [Real.neg_one_le_cos t, Real.cos_le_one t]

/-- Integration by parts under the rotation of the spin at x. The factor Φ does
not change under this rotation. -/
theorem integral_slope (hg : IsGibbsState β ν) (hF : Measurable F) (hFb : ∀ σ, |F σ| ≤ A)
    (hV : AEStronglyMeasurable V ν.toMeasure) (hΦ : Measurable Φ) (hΦb : ∀ σ, |Φ σ| ≤ B)
    (hΦi : ∀ t σ, Φ (swirlAt E x t σ) = Φ σ)
    (hl : ∀ᵐ σ ∂ν.toMeasure, ∀ s t, |F (swirlAt E x s σ) - F (swirlAt E x t σ)| ≤ C * |s - t|)
    (hd : ∀ᵐ σ ∂ν.toMeasure, HasDerivAt (fun t => F (swirlAt E x t σ)) (V σ) 0) :
    ∫ σ, V σ * Φ σ ∂ν.toMeasure = -∫ σ, F σ * recoil β E x σ * Φ σ ∂ν.toMeasure := by
  obtain ⟨σ₀⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  have hB : 0 ≤ B := (abs_nonneg _).trans (hΦb σ₀)
  have hA : 0 ≤ A := (abs_nonneg _).trans (hFb σ₀)
  have hb (σ) : ‖F σ * Φ σ‖ ≤ A * B := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hFb σ) (hΦb σ) (abs_nonneg _) hA
  have hFs (t : ℝ) : Measurable fun σ => F (swirlAt E x t σ) * Φ σ :=
    (hF.comp (measurable_swirlAt E x t)).mul hΦ
  have h1 : HasDerivAt (fun t => ∫ σ, F (swirlAt E x t σ) * Φ σ ∂ν.toMeasure)
      (∫ σ, V σ * Φ σ ∂ν.toMeasure) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_lip (bound := fun _ => C * B)
      (s := Set.univ) univ_mem (.of_forall fun t => (hFs t).aestronglyMeasurable) ?_
        (hV.mul hΦ.aestronglyMeasurable) ?_ (integrable_const _) ?_).2
    · refine Integrable.of_bound (hFs 0).aestronglyMeasurable (A * B) (.of_forall fun σ => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hFb _) (hΦb σ) (abs_nonneg _) hA
    · filter_upwards [hl] with σ hσ
      refine LipschitzOnWith.of_dist_le_mul fun s _ t _ => ?_
      rw [Real.dist_eq, Real.dist_eq, ← sub_mul, abs_mul, Real.coe_nnabs]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
      calc _ ≤ C * |s - t| * B := mul_le_mul (hσ s t) (hΦb σ) (abs_nonneg _)
            ((abs_nonneg _).trans (hσ s t))
        _ = _ := by ring
    · filter_upwards [hd] with σ hσ
      exact hσ.mul_const _
  let W (t : ℝ) (σ : SpinConfiguration N) := Real.exp (twistWeight β E x t σ)
  let W' (t : ℝ) (σ : SpinConfiguration N) := W t σ *
    (-Real.sin t * chord β E x σ - Real.cos t * recoil β E x σ)
  let D := 4 * (12 * |β|)
  have hD : 0 ≤ D := by positivity
  have hW (t : ℝ) : Measurable (W t) := Real.measurable_exp.comp (measurable_twistWeight β E x t)
  have hWb (t : ℝ) (σ) : W t σ ≤ Real.exp D := by
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [twistWeight_eq]
    exact abs_trig_le (abs_cos_sub_le t) ((Real.abs_sin_le_one t).trans one_le_two)
      (abs_chord_le β E x σ) (abs_recoil_le β E x σ)
  have hW'b (t : ℝ) (σ) : |W' t σ| ≤ Real.exp D * D := by
    simp only [W']
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (hWb t σ) (abs_trig_le ?_ ((Real.abs_cos_le_one t).trans one_le_two)
      (abs_chord_le β E x σ) (abs_recoil_le β E x σ)) (abs_nonneg _) (Real.exp_pos _).le
    rw [abs_neg]
    exact (Real.abs_sin_le_one t).trans one_le_two
  have hW'm : Measurable (W' 0) := (hW 0).mul
    ((continuous_const.mul (continuous_chord β E x)).sub
      (continuous_const.mul (continuous_recoil β E x))).measurable
  have hFΦ : Measurable fun σ => F σ * Φ σ := hF.mul hΦ
  have h2 : HasDerivAt (fun t => ∫ σ, W t σ * (F σ * Φ σ) ∂ν.toMeasure)
      (∫ σ, W' 0 σ * (F σ * Φ σ) ∂ν.toMeasure) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
      (F' := fun t σ => W' t σ * (F σ * Φ σ)) (bound := fun _ => Real.exp D * D * (A * B)) univ_mem
        (.of_forall fun t => ((hW t).mul hFΦ).aestronglyMeasurable) ?_
          (hW'm.mul hFΦ).aestronglyMeasurable (.of_forall fun σ t _ => ?_) (integrable_const _)
            (.of_forall fun σ t _ => (hasDerivAt_weight β E x σ t).mul_const _)).2
    · refine Integrable.of_bound ((hW 0).mul hFΦ).aestronglyMeasurable (Real.exp D * (A * B))
        (.of_forall fun σ => ?_)
      change ‖W 0 σ * (F σ * Φ σ)‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (hWb 0 σ) (hb σ) (norm_nonneg _) (Real.exp_pos _).le
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (hW'b t σ) (hb σ) (norm_nonneg _) (by positivity)
  have h3 : (fun t => ∫ σ, F (swirlAt E x t σ) * Φ σ ∂ν.toMeasure) =
      fun t => ∫ σ, W t σ * (F σ * Φ σ) ∂ν.toMeasure := funext fun t => by
    have h := integral_swirlAt hg E x t hFΦ
    simpa only [hΦi] using h
  rw [h3] at h1
  rw [h1.unique h2, ← integral_neg]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [W', W, twistWeight_eq, Real.cos_zero, Real.sin_zero, sub_self, zero_mul, Real.exp_zero]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
