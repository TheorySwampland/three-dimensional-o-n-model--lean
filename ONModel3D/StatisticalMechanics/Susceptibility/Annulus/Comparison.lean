module

public import ONModel3D.StatisticalMechanics.Susceptibility.Annulus.Cover
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Green

/-! The pointwise transverse comparison uses a quadratic moment. For the
geometric mean, the weighted form of 2ab ≤ a² + b² uses a cubic moment.
Both retain at least a fixed fraction of the prescribed mass in the
weighted exterior term of response/annulus.md (3). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Annulus

open Finset Filter
open PhaseDiagram.Decay.Radial (rad tendsto_box)

variable {g t v a : ℝ}

theorem direct_cost (ht : 0 ≤ t) (hv : 0 ≤ v) (h : t ≤ g)
    (hg : g ≤ v * (max 1 a) ^ 3) : t ≤ v + t / 4 + a ^ 2 * t := by
  rcases le_total a 1 with ha | ha
  · rw [max_eq_left ha, one_pow, mul_one] at hg
    exact h.trans (hg.trans ((le_add_of_nonneg_right (by positivity : 0 ≤ t / 4)).trans
      (le_add_of_nonneg_right (by positivity))))
  exact (le_mul_of_one_le_left ht (one_le_pow₀ ha)).trans (le_add_of_nonneg_left (by positivity))

theorem overlap_cost (ht : 0 ≤ t) (hv : 0 ≤ v) (ha : 0 ≤ a)
    (hg : g ≤ v * (max 1 a) ^ 3) : Real.sqrt (g * t) ≤ v + t / 4 + a ^ 3 * t := by
  have hm : (max 1 a) ^ 3 ≤ 1 + a ^ 3 := by
    rcases le_total a 1 with h | h
    · rw [max_eq_left h, one_pow]
      exact le_add_of_nonneg_right (by positivity)
    rw [max_eq_right h]
    exact le_add_of_nonneg_left zero_le_one
  have hx := mul_le_mul_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_left hm hv)) ht
  calc
    _ ≤ v + (1 + a ^ 3) * t / 4 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith only [hx, sq_nonneg (v - (1 + a ^ 3) * t / 4)]
    _ ≤ _ := by linarith only [show 0 ≤ a ^ 3 * t by positivity]

variable {G T H : Site → ℝ} {p R : ℕ} {u Q s : ℝ}

/-- The two readings have the same upper bound after summation. -/
theorem compare (hG : ∀ x, 0 ≤ G x) (ht : ∀ x, 0 ≤ T x) (hu : 0 ≤ u) (hQ : 0 < Q)
    (hs : Summable T) (hm : ∑' x, T x = s) (hx : s = 8 * ∑ x ∈ box R, G x)
    (hp : Summable fun x => (rad x : ℝ) ^ p * T x)
    (hb : (∑' x, (rad x : ℝ) ^ p * T x) / Q ^ p ≤ s / 4)
    (hl : Summable H) (hh : s ≤ ∑' x, H x)
    (hc : ∀ x, H x ≤ cover G R u Q x + T x / 4 + ((rad x : ℝ) / Q) ^ p * T x) :
    s ≤ 5616 * u * Q ^ 2 := by
  have hbox (M : ℕ) : ∑ x ∈ box M, H x ≤
      ((∑ x ∈ box R, G x) + 1404 * u * Q ^ 2) + s / 4 + s / 4 := by
    refine (sum_le_sum (fun x _ => hc x)).trans ?_
    simp only [sum_add_distrib, div_pow, div_mul_eq_mul_div, ← sum_div]
    refine add_le_add (add_le_add (cover_sum hG hu hQ R M) ?_) ?_
    · exact div_le_div_of_nonneg_right ((hs.sum_le_tsum _ fun x _ => ht x).trans_eq hm)
        (by norm_num)
    exact (div_le_div_of_nonneg_right (hp.sum_le_tsum _ fun x _ =>
      mul_nonneg (by positivity) (ht x)) (by positivity)).trans hb
  have h := hh.trans (le_of_tendsto' (hl.hasSum.comp tendsto_box) hbox)
  have hs' : 0 ≤ s := (tsum_nonneg ht).trans_eq hm
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Annulus
