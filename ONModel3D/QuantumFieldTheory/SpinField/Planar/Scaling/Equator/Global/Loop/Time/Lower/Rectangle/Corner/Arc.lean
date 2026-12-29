module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Corner.Bound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two corner margins exchange dominance at two points on the
boundary circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

open Filter Set
open scoped Topology

def circle (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

theorem circle_norm (θ : ℝ) : ‖circle θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem circle_re (θ : ℝ) : (circle θ).re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ

private theorem difference (a b r t : ℝ) :
    A a b r (circle t) - B a b r (circle t) =
      (a ^ 2 - b ^ 2) * (1 + r ^ 2) + 2 * r * (a ^ 2 + b ^ 2) * Real.cos t := by
  have hs : (circle t).re ^ 2 + (circle t).im ^ 2 = 1 := by
    rw [← norm_sq, circle_norm, one_pow]
  rw [← circle_re, A, B, z_re, z_im, w_re, w_im]
  calc
    _ = (a ^ 2 - b ^ 2) * (1 + r ^ 2 * ((circle t).re ^ 2 + (circle t).im ^ 2)) +
        2 * r * (a ^ 2 + b ^ 2) * (circle t).re := by ring
    _ = _ := by rw [hs, mul_one]

theorem arc {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (h : d < distance a b) :
    ∃ r θ : ℝ, d / distance a b < r ∧ r < 1 ∧ 0 < θ ∧ θ < Real.pi ∧
      (∀ t ∈ Icc (-θ) θ, B a b r (circle t) ≤ A a b r (circle t)) ∧
      (∀ t ∈ Icc θ (2 * Real.pi - θ), A a b r (circle t) ≤ B a b r (circle t)) ∧
      A a b r (circle θ) = B a b r (circle θ) ∧ A a b r (circle (-θ)) = B a b r (circle (-θ)) := by
  have hD : 0 < distance a b := distance_pos ha
  have hbase : d / distance a b < 1 := (div_lt_one hD).mpr h
  have hab : 0 < a ^ 2 + b ^ 2 := add_pos (pow_pos ha _) (pow_pos hb _)
  let c (r : ℝ) := (b ^ 2 - a ^ 2) * (1 + r ^ 2) / (2 * r * (a ^ 2 + b ^ 2))
  have hc : ContinuousAt c 1 := by
    dsimp only [c]
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  have hcone : c 1 = (b ^ 2 - a ^ 2) / (a ^ 2 + b ^ 2) := by
    dsimp only [c]
    rw [one_pow, mul_one, one_add_one_eq_two, mul_comm (b ^ 2 - a ^ 2),
      mul_div_mul_left _ _ two_ne_zero]
  have hc1 : c 1 ∈ Ioo (-1 : ℝ) 1 := by
    rw [hcone]
    exact ⟨(lt_div_iff₀ hab).mpr (by nlinarith only [sq_pos_of_pos hb]),
      (div_lt_one hab).mpr (by nlinarith only [sq_pos_of_pos ha])⟩
  have he : ∀ᶠ r in 𝓝[<] (1 : ℝ), c r ∈ Ioo (-1 : ℝ) 1 :=
    (hc.eventually_mem (Ioo_mem_nhds hc1.1 hc1.2)).filter_mono nhdsWithin_le_nhds
  have hrange : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (d / distance a b) 1 := Ioo_mem_nhdsLT hbase
  obtain ⟨r, hr, hr'⟩ := (hrange.and he).exists
  have hrpos : 0 < r := (div_pos hd hD).trans hr.1
  have hden : 0 < 2 * r * (a ^ 2 + b ^ 2) := mul_pos (mul_pos zero_lt_two hrpos) hab
  let θ := Real.arccos (c r)
  have hθ : 0 < θ := Real.arccos_pos.mpr hr'.2
  have hθπ : θ < Real.pi := Real.arccos_lt_pi.mpr hr'.1
  have hcos : Real.cos θ = c r := Real.cos_arccos hr'.1.le hr'.2.le
  have hdiff (t : ℝ) : A a b r (circle t) - B a b r (circle t) =
      (2 * r * (a ^ 2 + b ^ 2)) * (Real.cos t - c r) := by
    have hcancel : c r * (2 * r * (a ^ 2 + b ^ 2)) =
        (b ^ 2 - a ^ 2) * (1 + r ^ 2) := div_mul_cancel₀ _ hden.ne'
    rw [difference, mul_sub, mul_comm (2 * r * (a ^ 2 + b ^ 2)) (c r), hcancel]
    ring
  refine ⟨r, θ, hr.1, hr.2, hθ, hθπ, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht' : Real.cos θ ≤ Real.cos t := by
      rw [← Real.cos_abs t]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθπ.le (abs_le.mpr ht)
    apply sub_nonneg.mp
    rw [hdiff, ← hcos]
    exact mul_nonneg hden.le (sub_nonneg.mpr ht')
  · intro t ht
    have ht' : Real.cos t ≤ Real.cos θ := by
      by_cases htπ : t ≤ Real.pi
      · exact Real.cos_le_cos_of_nonneg_of_le_pi hθ.le htπ ht.1
      · rw [← Real.cos_two_pi_sub t]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hθ.le (by linarith only [lt_of_not_ge htπ])
          (by linarith only [ht.2])
    apply sub_nonpos.mp
    rw [hdiff, ← hcos]
    exact mul_nonpos_of_nonneg_of_nonpos hden.le (sub_nonpos.mpr ht')
  · exact sub_eq_zero.mp (by rw [hdiff, hcos, sub_self, mul_zero])
  · exact sub_eq_zero.mp (by rw [hdiff, Real.cos_neg, hcos, sub_self, mul_zero])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
