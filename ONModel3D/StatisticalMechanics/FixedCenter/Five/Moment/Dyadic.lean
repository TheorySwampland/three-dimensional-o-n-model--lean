module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Radius
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing a geometric sequence of bounds on sublevel sets. Each positive
reading belongs to at least one of the corresponding dyadic shells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open Filter MeasureTheory Set

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

private theorem integral_cover {f : Ω → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (A : ℕ → Set Ω) (ha : ∀ n, MeasurableSet (A n)) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (h : ∀ᵐ x ∂μ, 0 < f x → ∃ n, x ∈ A n ∧ f x ≤ w n)
    {b : ℕ → ℝ} {B : ℝ} (hb : HasSum b B)
    (hl : ∀ n, w n * μ.real (A n) ≤ b n) : Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  have hbn (n : ℕ) : 0 ≤ b n := (mul_nonneg (hw n) measureReal_nonneg).trans (hl n)
  let g (n : ℕ) : Ω → ENNReal := (A n).indicator (fun _ => ENNReal.ofReal (w n))
  have hg (n) : Measurable (g n) := measurable_const.indicator (ha n)
  have he : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal B := by
    calc
      _ ≤ ∫⁻ x, ∑' n, g n x ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [h] with x hx
        rcases (hn x).eq_or_lt with hz | hz
        · simp [← hz]
        obtain ⟨n, hmem, hle⟩ := hx hz
        refine le_trans ?_ (le_tsum (fun j => g j x) n)
        rw [show g n x = ENNReal.ofReal (w n) from indicator_of_mem hmem _]
        exact ENNReal.ofReal_le_ofReal hle
      _ ≤ _ := by
        rw [lintegral_tsum (fun i => (hg i).aemeasurable), ← hb.tsum_eq,
          ENNReal.ofReal_tsum_of_nonneg hbn hb.summable]
        refine tsum_le_tsum fun i => ?_
        rw [show g i = _ from rfl, lintegral_indicator (ha i), lintegral_const,
          Measure.restrict_apply_univ]
        have hi := ENNReal.ofReal_le_ofReal (hl i)
        rwa [ENNReal.ofReal_mul (hw i), measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hi
  have hp : 0 ≤ᵐ[μ] f := .of_forall hn
  have hi := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable hp).mp
    (he.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp] at he
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff (by rw [← hb.tsum_eq]; exact tsum_nonneg hbn)).mp he⟩

private theorem scale_power {q t : ℝ} (hq : 0 < q) (ht : 0 < t) (C l : ℝ) (n : ℕ) :
    (t * q ^ (n+1)) ^ (-l) * (C * (t * q ^ n) ^ 2) =
      (C * q ^ (-l)) * t ^ (2-l) * (q ^ (2-l)) ^ n := by
  rw [Real.mul_rpow ht.le (by positivity), pow_succ,
    Real.mul_rpow (by positivity : 0 ≤ q ^ n) hq.le,
    Real.rpow_sub ht, Real.rpow_sub hq, Real.rpow_two, Real.rpow_two, Real.rpow_neg hq.le,
    Real.rpow_neg ht.le, Real.rpow_neg (by positivity : 0 ≤ q ^ n),
    ← Real.rpow_natCast_mul hq.le, mul_comm (n:ℝ), Real.rpow_mul_natCast hq.le,
    div_pow, ← pow_mul, mul_comm 2 n, pow_mul]
  ring

/-- A quadratic sublevel bound gives the expected truncated negative power. -/
theorem dyadic_bound {X : Ω → ℝ} (hx : Measurable X) (hp : ∀ x, 0 ≤ X x)
    (ha : ∀ᵐ x ∂μ, 0 < X x) {C : ℝ} (hC : ∀ t : ℝ, 0 < t → μ.real {x | X x ≤ t} ≤ C * t ^ 2)
    {l r : ℝ} (hl : 0 ≤ l) (hl' : l < 2) (hr : 0 < r) :
    let f := fun x => if X x < r then X x ^ (-l) else 0
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤
      (C * (1/2 : ℝ) ^ (-l)) * r ^ (2-l) * (1 - (1/2 : ℝ) ^ (2-l))⁻¹ := by
  let q : ℝ := 1/2
  have hq : 0 < q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  have hlt := Real.rpow_lt_one hq.le hq' (sub_pos.mpr hl')
  have hs := (hasSum_geometric_of_lt_one (by positivity) hlt).mul_left
    (C * q ^ (-l) * r ^ (2-l))
  refine integral_cover (Measurable.ite (measurableSet_lt hx measurable_const)
    (hx.pow_const _) measurable_const) (fun x => ?_) (fun n => {x | X x ≤ r * q ^ n})
    (fun _ => measurableSet_le hx measurable_const) (fun n => (r * q ^ (n+1)) ^ (-l))
    (fun _ => by positivity) ?_ hs (fun n => ?_)
  · split
    · exact Real.rpow_nonneg (hp _) _
    · exact le_rfl
  · filter_upwards [ha] with x hpos h
    by_cases he : X x < r
    · obtain ⟨n, h1, h2⟩ := exists_nat_pow_near_of_lt_one (div_pos hpos hr)
        ((div_le_one hr).mpr he.le) hq hq'
      refine ⟨n, (div_le_iff₀' hr).mp h2, ?_⟩
      rw [ite_eq_left he]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) ((lt_div_iff₀' hr).mp h1).le (neg_nonpos.mpr hl)
    · simp [he] at h
  · exact (mul_le_mul_of_nonneg_left (hC _ (by positivity)) (by positivity)).trans_eq
      (scale_power hq hr C l n)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
