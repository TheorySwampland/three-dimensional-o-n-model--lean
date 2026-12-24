module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Inverse
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Power
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Price
import ONModel3D.StatisticalMechanics.Stiffness.Span.Power
import ONModel3D.StatisticalMechanics.Stiffness.Cut.Input
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The product of the two mean signs, each divided by its amplitude, has inverse
moments of every order below three, uniform in both sites,
continuity/stem.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory PhaseDiagram
open Color (amplitude magnet IsAligned)
open Mark (Axes)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {E : Axes N}

/-- The exponential tail of the cost of the two mean signs. -/
theorem exists_ratio_tail (hβ : 0 < β) (hν : IsPhase β ν) (hE : IsAligned E ν) {p : ℝ} (hp : 0 < p)
    (hp3 : p < 3) : ∃ r₀ : ℝ, ∀ r : ℝ, r₀ ≤ r → ∀ x y : Site,
      ν.toMeasure.real {σ | r ≤ -Real.log (ratio β E x y σ)} ≤ 13 * Real.exp (-(p * r)) := by
  have hN := Cut.two_le_of_axes E
  have hpq : 0 < ⟪E.q, magnetization ν⟫_ℝ := hE.equal ▸ hE.positive
  have hb := bondCost_nonneg hβ
  set P := (p + 3) / 2 with hP
  have hP0 : 0 < P := by positivity
  have hP3 : P < 3 := by linarith only [hP, hp3]
  have hPp : 0 < P - p := by linarith only [hP, hp3]
  obtain ⟨C, hC, hexp⟩ := exists_exponential N hβ.le (θ := (1 + P / 3) / 2) (by positivity)
    (by linarith only [hP3])
  let δ := (P - p) / P
  have hδ : 0 < δ := by positivity
  have hδP : P * δ = P - p := mul_div_cancel₀ _ hP0.ne'
  let D := 16 * C + 10 * bondCost β + 1
  have hD : 0 < D := by positivity
  let ε := min (δ / (4 * D)) (1 / 8)
  have hε : 0 < ε := by positivity
  have hεD : 4 * D * ε ≤ δ := by
    have h := (le_div_iff₀ (by positivity)).mp (min_le_left (δ / (4 * D)) (1 / 8))
    linarith only [h]
  have hε8 : ε ≤ 1 / 8 := min_le_right _ _
  obtain ⟨r₁, hr₁⟩ := isShallow hN hβ hν E.norm_p hE.positive 1 (ε ^ 3) p (δ / 4) one_pos
    (by positivity) hp (by positivity)
  obtain ⟨r₂, hr₂⟩ := isShallow hN hβ hν E.norm_q hpq 1 (ε ^ 3) p (δ / 4) one_pos
    (by positivity) hp (by positivity)
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp ((eventually_ge_atTop r₁).and ((eventually_ge_atTop r₂).and
    ((eventually_ge_atTop (1 / ε)).and ((eventually_ge_atTop (8 * P / (1 - P / 3) / ε)).and
      (eventually_ge_atTop (2:ℝ))))))
  refine ⟨r₀, fun r hr x y => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr₀ r hr
  have hr0 : 0 < r := two_pos.trans_le h5
  have hεr : 1 ≤ ε * r := by
    have := (div_le_iff₀ hε).mp h3
    linarith only [this]
  let n := ⌈ε * r⌉₊
  have hn1 : ε * r ≤ n := Nat.le_ceil _
  have hn2 : (n:ℝ) ≤ 2 * (ε * r) := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ ε * r by positivity)).le
    linarith only [this, hεr]
  have hn0 : (0:ℝ) < n := by linarith only [hn1, hεr]
  have hn : 1 ≤ n := Nat.cast_pos.mp hn0
  have hn3 : ε ^ 3 * r ^ 3 ≤ (n:ℝ) ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hn1 3
  have h13 : 0 < 1 - P / 3 := by linarith only [hP3]
  have hθ : 2 * P * (1 / 6 + 2 / (n:ℝ)) ≤ (1 + P / 3) / 2 := by
    have e1 := (div_le_iff₀ hε).mp h4
    have e2 : 8 * P / (1 - P / 3) ≤ n := by linarith only [e1, hn1]
    rw [div_le_iff₀ h13] at e2
    have e3 : 2 * P * (1 / 6 + 2 / (n:ℝ)) = P / 3 + 4 * P / n := by ring
    have e4 : 4 * P / (n:ℝ) ≤ (1 - P / 3) / 2 := by
      rw [div_le_iff₀ hn0]
      linarith only [e2]
    linarith only [e3, e4]
  have hbox : 2 * n + 1 ≤ ⌊1 * r⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    have := mul_le_mul_of_nonneg_right hε8 hr0.le
    linarith only [this, hn2, h5]
  have hsum : P * (16 * C * n + (8 * n + 2) * bondCost β + 2 * (δ / 4 * r)) ≤ (P - p) * r := by
    rw [← hδP, mul_assoc P δ r]
    refine mul_le_mul_of_nonneg_left ?_ hP0.le
    have hn1' : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have e1 := mul_le_mul_of_nonneg_right hn1' hb
    have e2 := mul_le_mul_of_nonneg_left hn2 hD.le
    have e3 := mul_le_mul_of_nonneg_right hεD hr0.le
    have e4 : D * n = 16 * C * n + 10 * n * bondCost β + n := by simp only [D]; ring
    linarith only [e1, e2, e3, e4, hn0]
  have hmain := real_ratio_le hβ hP0 hn hθ
    (ae_regular hN hβ hν (u := unitSpin E.p E.norm_p) hE.positive)
    (ae_regular hN hβ hν (u := unitSpin E.q E.norm_q) hpq) (hexp ν hν.gibbs E)
    (t := δ / 4 * r) (Q := Real.exp (-(p * r))) (fun c S hS hcard => by
      have h6 : ε ^ 3 * r ^ 3 ≤ (S.card : ℝ) := by rw [hcard]; exact_mod_cast hn3
      have hS' := hS.trans (ball_mono c hbox)
      exact ⟨hr₁ r h1 c S hS' h6, hr₂ r h2 c S hS' h6⟩) hsum x y
  linarith only [hmain]

/-- Inverse moments of every order below three. -/
theorem hasInverseMoments (hβ : 0 < β) (hν : IsPhase β ν) (hE : IsAligned E ν) :
    HasInverseMoments β ν E := by
  intro p hp hp3
  have hN := Cut.two_le_of_axes E
  have hpq : 0 < ⟪E.q, magnetization ν⟫_ℝ := hE.equal ▸ hE.positive
  set q := (p + 3) / 2 with hq
  have hq0 : 0 < q := by positivity
  obtain ⟨r₀, hr₀⟩ := exists_ratio_tail hβ hν hE hq0 (by linarith only [hq, hp3])
  let C := 13 + Real.exp (q * |r₀|)
  have hC : 0 ≤ C := by positivity
  let K := p * (2 ^ p / p + C * (2 ^ (p - q) / (q - p)))
  have hqp : p < q := by linarith only [hq, hp3]
  have hK : 0 ≤ K := by
    have := sub_pos.mpr hqp
    positivity
  refine ⟨K, fun x y => ?_⟩
  have h0 (σ : SpinConfiguration N) : 0 ≤ ratio β E x y σ := mul_nonneg
    (div_nonneg (Color.magnet_nonneg hβ.le le_rfl (Color.amplitude_nonneg _ σ) x)
      (Color.amplitude_nonneg _ σ x))
    (div_nonneg (Color.magnet_nonneg hβ.le le_rfl (Color.amplitude_nonneg _ σ) y)
      (Color.amplitude_nonneg _ σ y))
  let u := unitSpin E.p E.norm_p
  let v := unitSpin E.q E.norm_q
  have hm : Measurable fun σ : SpinConfiguration N => ratio β E x y σ :=
    ((Color.measurable_magnet hβ.le 0 u x).div (Color.measurable_amplitude u x)).mul
      ((Color.measurable_magnet hβ.le 0 v y).div (Color.measurable_amplitude v y))
  have htail (s : ℝ) (hs : 2 ≤ s) :
      ν.toMeasure.real {σ | s < (ratio β E x y σ)⁻¹} ≤ C * s ^ (-q) := by
    have hs0 : 0 < s := two_pos.trans_le hs
    have he : s ^ (-q) = Real.exp (-(q * Real.log s)) := by
      rw [Real.rpow_def_of_pos hs0]
      exact congrArg Real.exp (by ring)
    rw [he]
    rcases le_total r₀ (Real.log s) with h | h
    · have hsub : {σ | s < (ratio β E x y σ)⁻¹} ⊆ {σ | Real.log s ≤ -Real.log (ratio β E x y σ)} := by
        intro σ hσ
        rw [Set.mem_ofPred_eq, ← Real.log_inv]
        exact Real.log_le_log hs0 (le_of_lt hσ)
      refine (measureReal_mono hsub).trans ((hr₀ _ h x y).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le
    · refine measureReal_le_one.trans ?_
      have h1 : 1 ≤ Real.exp (q * |r₀|) * Real.exp (-(q * Real.log s)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have := mul_le_mul_of_nonneg_left (h.trans (le_abs_self r₀)) hq0.le
        linarith only [this]
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      exact le_add_of_nonneg_left (by norm_num)
  have h1 := Span.lintegral_rpow_le_of_tail (μ := ν.toMeasure)
    (f := fun σ => (ratio β E x y σ)⁻¹) (fun σ => inv_nonneg.mpr (h0 σ)) hm.inv hC hp hqp htail
  have he (σ : SpinConfiguration N) : (ratio β E x y σ)⁻¹ ^ p = ratio β E x y σ ^ (-p) := by
    rw [Real.inv_rpow (h0 σ), Real.rpow_neg (h0 σ)]
  simp only [he] at h1
  have hn : 0 ≤ᵐ[ν.toMeasure] fun σ => ratio β E x y σ ^ (-p) :=
    ae_of_all _ fun σ => Real.rpow_nonneg (h0 σ) _
  have hms : AEStronglyMeasurable (fun σ => ratio β E x y σ ^ (-p)) ν.toMeasure :=
    (hm.pow_const (-p)).aestronglyMeasurable
  refine ⟨⟨hms, (hasFiniteIntegral_iff_ofReal hn).mpr (h1.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hms]
  exact ENNReal.toReal_le_of_le_ofReal hK h1

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
