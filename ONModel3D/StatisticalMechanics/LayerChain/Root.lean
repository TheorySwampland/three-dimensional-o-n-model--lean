module

public import ONModel3D.StatisticalMechanics.Averaging
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A uniform root in a centered cube, as in center-plane/short.md,
lines 22–30. A fixed displacement changes only a vanishing fraction of
the sum, uniformly over the sequence of input laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open Filter MeasureTheory PhaseDiagram
open scoped Topology ENNReal

variable {N : ℕ+}

def rooted (n : ℕ) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    ProbabilityMeasure (SpinConfiguration N) :=
  ⟨((box n).card : ℝ≥0∞)⁻¹ • ∑ x ∈ box n, (translate x μ).toMeasure, by
    constructor
    rw [smul_apply, smul_eq_mul, sum_apply]
    simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by rw [Pressure.box_card]; positivity) (ENNReal.natCast_ne_top _)⟩

private theorem integral_rooted_translate (n : ℕ) (μ : ProbabilityMeasure (SpinConfiguration N))
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) :
    (∫ σ, F σ ∂(rooted n μ).toMeasure) =
      (∑ x ∈ box n, ∫ σ, F σ ∂(translate x μ).toMeasure) / ((box n).card : ℝ) := by
  change (∫ σ, F σ ∂(((box n).card : ℝ≥0∞)⁻¹ • ∑ x ∈ box n, (translate x μ).toMeasure)) = _
  rw [integral_smul_measure, integral_finsetSum_measure
    (fun _ _ => hf.integrable_of_hasCompactSupport (.of_compactSpace _)),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem integral_rooted (n : ℕ) (μ : ProbabilityMeasure (SpinConfiguration N))
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) :
    (∫ σ, F σ ∂(rooted n μ).toMeasure) =
      (∑ x ∈ box n, ∫ σ, F (shift x σ) ∂μ.toMeasure) / ((box n).card : ℝ) := by
  simp only [integral_rooted_translate n μ hf, integral_translate _ _ hf]

theorem tendsto_box_collar (k : ℕ) :
    Tendsto (fun n => (((box (n+k)).card : ℝ) - (box n).card) / (box n).card)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n+1; omega) tendsto_id
  have h := (tendsto_const_div_atTop_nhds_zero_nat (2 * (k : ℝ))).comp ht
  have hs := ((h.const_add 1).pow 3).sub_const 1
  simp only [Function.comp_apply, add_zero, one_pow, sub_self] at hs
  refine hs.congr' (Eventually.of_forall fun n => ?_)
  have hn : 0 < ((box n).card : ℝ) := by rw [Pressure.box_card]; positivity
  dsimp only
  rw [sub_div, div_self hn.ne', Pressure.box_card, Pressure.box_card,
    Nat.cast_pow, Nat.cast_pow, ← div_pow]
  push_cast
  congr 2
  field_simp
  ring

private theorem sum_error {S T : Finset Site} (h : S ⊆ T)
    {f : Site → ℝ} {B : ℝ} (hf : ∀ x, |f x| ≤ B) :
    |(∑ x ∈ T, f x) - ∑ x ∈ S, f x| ≤ ((T.card : ℝ) - S.card) * B := by
  rw [← Finset.sum_sdiff_eq_sub h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ B (fun x _ => hf x)).trans_eq ?_
  rw [nsmul_eq_mul, Finset.card_sdiff_of_subset h, Nat.cast_sub (Finset.card_le_card h)]

private theorem shift_error {a : Site} {k : ℕ} (ha : a ∈ box k)
    (n : ℕ) {f : Site → ℝ} {B : ℝ} (hf : ∀ x, |f x| ≤ B) :
    |(∑ x ∈ box n, f (a+x)) - ∑ x ∈ box n, f x| ≤
      (((box (n+k)).card : ℝ) - (box n).card) * (B + B) := by
  have hi : box n ⊆ box (n+k) := by
    intro x hx
    rw [Pressure.box_mem_iff] at hx ⊢
    intro i
    have := hx i
    omega
  have hj : move a (box n) ⊆ box (n+k) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    change a + x ∈ box (n+k)
    rw [Pressure.box_mem_iff] at hx ha ⊢
    intro i
    rw [Pi.add_apply]
    have := hx i
    have := ha i
    omega
  have h := sum_error hj hf
  rw [move, Finset.sum_map, Finset.card_map, abs_sub_comm] at h
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add h (sum_error hi hf))

variable {μ : ProbabilityMeasure (SpinConfiguration N)}
    {u : ℕ → ProbabilityMeasure (SpinConfiguration N)}

private theorem tendsto_rooted_difference (a : Site)
    (u : ℕ → ProbabilityMeasure (SpinConfiguration N)) (F : C(SpinConfiguration N, ℝ)) :
    Tendsto (fun n => (∫ σ, F σ ∂(translate a (rooted n (u n))).toMeasure) -
      ∫ σ, F σ ∂(rooted n (u n)).toMeasure) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := (eventually_subset_box {a}).exists
  have ha := hk (Finset.mem_singleton_self a)
  have hs := (tendsto_box_collar k).mul_const (‖F‖ + ‖F‖)
  rw [zero_mul] at hs
  refine squeeze_zero_norm (fun n => ?_) hs
  let f (x : Site) := ∫ σ, F σ ∂(translate x (u n)).toMeasure
  have hf (x : Site) : |f x| ≤ ‖F‖ := by
    rw [← Real.norm_eq_abs]
    exact integral_bound _ F
  have he (x : Site) :
      (∫ σ, F (shift a σ) ∂(translate x (u n)).toMeasure) = f (a+x) := by
    rw [← integral_translate a _ F.continuous, translate_add, add_comm x a]
  rw [integral_translate a _ F.continuous,
    integral_rooted_translate n _ (F := fun σ => F (shift a σ))
      (F.continuous.comp (continuous_shift a)),
    integral_rooted_translate n _ F.continuous, ← sub_div, norm_div, Real.norm_natCast,
    Real.norm_eq_abs, div_mul_eq_mul_div]
  simp only [he]
  exact div_le_div_of_nonneg_right (shift_error ha n hf) (Nat.cast_nonneg _)

theorem stationary_of_rooted_cluster
    (hc : MapClusterPt μ atTop (fun n => rooted n (u n))) : IsTranslationInvariant μ := by
  apply (translationInvariant_iff μ).mpr
  intro a
  apply ext_of_observe
  intro S F
  apply sub_eq_zero.mp
  have hr := ProbabilityMeasure.continuous_integral_continuousMap (observe F)
  have hd := hc.continuousAt_comp ((hr.comp (continuous_translate a)).sub hr).continuousAt
  exact eq_of_nhds_neBot (hd.clusterPt.mono (tendsto_rooted_difference a u (observe F)))

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
