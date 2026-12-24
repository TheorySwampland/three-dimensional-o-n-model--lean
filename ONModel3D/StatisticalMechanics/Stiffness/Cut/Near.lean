module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Remote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The quadrant derivative of the averaged prediction inside the larger box.
Its weighted square norm at a site is bounded by the mean increments in the
dyadic cubes, and their squares are summed with the budget of the random set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory
open Mark (Axes)
open Color (shade Disintegrates)
open scoped Topology ENNReal

variable {N : ℕ+} {β C CD ε : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : SpinConfiguration N → ℝ} {x : Site} {q J M n R : ℕ}
  {K : Site → SpinConfiguration N → ℝ} {w : Finset Site → ℝ} {η : SpinConfiguration N}
  {g : Site → SpinConfiguration N → Signs → ℝ} {b : ℝ}
  {Δ : Finset Site → Site → SpinConfiguration N → ℝ}

theorem IsSetting.fits_near (h : IsSetting ν CD M n w F Δ) (hr : IsReading g b) (hβ : 0 ≤ β)
    (hg : IsGibbsState β ν)
    (hdis : Disintegrates β 0 E ν) (hs : ∀ᵐ η ∂(shade E ν).toMeasure, IsSignBound β E q C K η)
    (hC : 0 ≤ C) (hCD : 0 ≤ CD) (hKm : ∀ x, Measurable (K x)) (hK : ∀ x η, 1 ≤ K x η)
    (hJ : 1 ≤ J) (x : Site) :
    Fits (shade E ν).toMeasure
      (fun η => respond β E g (rough β ν M w F) (blend M w Δ) x η / K x η)
      ((√CD + 2 * b + b * C) *
        (∑ j ∈ Finset.range J, ((2:ℝ) ^ j) ^ (-(q:ℝ)) *
            jump M w (fun T => gain ν F T) x (2 * 2 ^ j) +
          ((2:ℝ) ^ J) ^ (-(q:ℝ)) * √(∫ σ, F σ ^ 2 ∂ν.toMeasure))) := by
  let A := √CD + 2 * b + b * C
  let a (j : ℕ) : ℝ := ((2:ℝ) ^ j) ^ (-(q:ℝ))
  let t : ℝ := a J * √(∫ σ, F σ ^ 2 ∂ν.toMeasure)
  let W (T : Finset Site) : ℝ := gain ν F T
  have h1 := Fits.sum (s := live M w) fun S hS => ((h.loose S (h.live_subset hS)).fits hβ hr hg hdis hs
    hC hCD hKm hK h.continuous (h.exterior S (h.live_subset hS)) hJ x).const_mul (w S)
  have e1 : (fun η => ∑ S ∈ live M w, w S *
      (respond β E g (predict β ν S F) (Δ S) x η / K x η)) =
      fun η => respond β E g (rough β ν M w F) (blend M w Δ) x η / K x η := by
    funext η
    rw [h.respond_rough hr, Finset.sum_div]
    exact Finset.sum_congr rfl fun S _ => (mul_div_assoc _ _ _).symm
  have e2 : ∑ S ∈ live M w, |w S| * (A * (∑ j ∈ Finset.range J, a j * incr W S x (2 * 2 ^ j) + t)) =
      A * (∑ j ∈ Finset.range J, a j * jump M w W x (2 * 2 ^ j) + t) := by
    have e3 (j : ℕ) : jump M w W x (2 * 2 ^ j) = ∑ S ∈ live M w, w S * incr W S x (2 * 2 ^ j) :=
      sum_live M w fun S => incr W S x (2 * 2 ^ j)
    have e4 (S : Finset Site) : |w S| * (A * (∑ j ∈ Finset.range J, a j * incr W S x (2 * 2 ^ j) + t)) =
        A * (∑ j ∈ Finset.range J, a j * (w S * incr W S x (2 * 2 ^ j)) + w S * t) := by
      rw [abs_of_nonneg (h.mixture.nonneg S), mul_left_comm, mul_add, Finset.mul_sum]
      exact congrArg (A * ·) (congrArg (· + _) (Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _))
    simp only [e4, e3, ← Finset.mul_sum]
    rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul, sum_live_one h.mixture, one_mul]
    simp only [Finset.mul_sum]
  rw [e1] at h1
  exact h1.mono e2.le

theorem card_box (m : ℕ) : ((box m).card : ℝ) = (2 * m + 1) ^ 3 := by
  have h : (box m).card = (2 * m + 1) ^ 3 := by
    rw [box, Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  exact_mod_cast h

/-- The remainder after the largest cube is negligible. -/
theorem eventually_top (q : ℕ) (hq : 120 ≤ q) (c : ℝ) : ∀ᶠ R : ℕ in atTop,
    ∃ J : ℕ, 1 ≤ J ∧ (2:ℝ) ^ J ≤ (R:ℝ) ^ (1/8 : ℝ) ∧
      ((box (2 * extent R)).card : ℝ) * (((2:ℝ) ^ J) ^ (-(q:ℝ))) ^ 2 * c ≤ 1 / (R:ℝ) ^ 2 := by
  filter_upwards [eventually_extent_le, eventually_ge_atTop 256, eventually_ge_atTop ⌈125 * |c|⌉₊]
    with R hM h1 hc
  have hR : (256:ℝ) ≤ R := by exact_mod_cast h1
  have hR0 : (0:ℝ) < R := by linarith only [hR]
  obtain ⟨J, hJ, hJ'⟩ := exists_top R (by omega)
  have h2 : (2:ℝ) ≤ (R:ℝ) ^ (1/8 : ℝ) := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by norm_num) hR (by norm_num))
    rw [show (256:ℝ) = 2 ^ (8:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hJ1 : 1 ≤ J := by
    by_contra! h0
    obtain rfl : J = 0 := by omega
    norm_num at hJ'
    linarith only [h2, hJ']
  refine ⟨J, hJ1, hJ, ?_⟩
  have h3 : (R:ℝ) ^ (1/8 : ℝ) ≤ ((2:ℝ) ^ J) ^ 2 := by
    refine hJ'.le.trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : (R:ℝ) ^ 15 ≤ (((2:ℝ) ^ J) ^ q) ^ 2 := by
    calc (R:ℝ) ^ 15 = ((R:ℝ) ^ (1/8 : ℝ)) ^ 120 := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
          norm_num
      _ ≤ ((R:ℝ) ^ (1/8 : ℝ)) ^ q := pow_le_pow_right₀ (by linarith only [h2]) hq
      _ ≤ (((2:ℝ) ^ J) ^ 2) ^ q := pow_le_pow_left₀ (by positivity) h3 q
      _ = _ := pow_right_comm _ _ _
  have h5 : ((box (2 * extent R)).card : ℝ) ≤ 125 * (R:ℝ) ^ 12 := by
    rw [card_box]
    have h6 : (1:ℝ) ≤ (R:ℝ) ^ 4 := one_le_pow₀ (by linarith only [hR])
    refine (pow_le_pow_left₀ (by positivity) (show 2 * ((2 * extent R : ℕ) : ℝ) + 1 ≤ 5 * (R:ℝ) ^ 4 by
      push_cast
      linarith only [hM, h6]) 3).trans_eq ?_
    ring
  have h7 : 125 * |c| ≤ R := Nat.ceil_le.mp hc
  have hp : 0 < (((2:ℝ) ^ J) ^ q) ^ 2 := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow, le_div_iff₀ (by positivity)]
  have h8 : ((box (2 * extent R)).card : ℝ) * c * (R:ℝ) ^ 2 ≤ (((2:ℝ) ^ J) ^ q) ^ 2 := by
    refine le_trans ?_ h4
    calc ((box (2 * extent R)).card : ℝ) * c * (R:ℝ) ^ 2 ≤
          (125 * (R:ℝ) ^ 12) * |c| * (R:ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (mul_le_mul_of_nonneg_left (le_abs_self c) (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonneg_right h5 (abs_nonneg c))
      _ = (125 * |c|) * (R:ℝ) ^ 14 := by ring
      _ ≤ R * (R:ℝ) ^ 14 := mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = _ := by ring
  refine le_trans (le_of_eq ?_) ((div_le_one hp).mpr h8)
  rw [div_eq_mul_inv]
  ring

/-- The budget inside the larger box. -/
theorem IsSetting.sum_near_le (h : IsSetting ν CD M n w F Δ) (hr : IsReading g b) (hβ : 0 ≤ β)
    (hg : IsGibbsState β ν) (hdis : Disintegrates β 0 E ν)
    (hs : ∀ᵐ η ∂(shade E ν).toMeasure, IsSignBound β E q C K η) (hC : 0 ≤ C) (hCD : 0 ≤ CD)
    (hKm : ∀ x, Measurable (K x)) (hK : ∀ x η, 1 ≤ K x η) (hJ : 1 ≤ J) {p : ℕ} (hq : p + 1 ≤ q)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ j < J, ∑ x ∈ box (2 * M),
      jump M w (fun T => gain ν F T) x (2 * 2 ^ j) ^ 2 ≤ T * (2 ^ j) ^ p) {δ : ℝ}
    (hδ : ((box (2 * M)).card : ℝ) * (((2:ℝ) ^ J) ^ (-(q:ℝ))) ^ 2 * ∫ σ, F σ ^ 2 ∂ν.toMeasure ≤ δ) :
    ∑ x ∈ box (2 * M), ∫⁻ η, ‖respond β E g (rough β ν M w F) (blend M w Δ) x η /
        K x η‖ₑ ^ 2 ∂(shade E ν).toMeasure ≤
      ENNReal.ofReal (2 * (√CD + 2 * b + b * C) ^ 2 * (4 * T + δ)) := by
  let A := √CD + 2 * b + b * C
  let a (j : ℕ) : ℝ := ((2:ℝ) ^ j) ^ (-(q:ℝ))
  let I : ℝ := ∫ σ, F σ ^ 2 ∂ν.toMeasure
  have hI : 0 ≤ I := integral_nonneg fun σ => sq_nonneg _
  have hf (x : Site) := h.fits_near hr hβ hg hdis hs hC hCD hKm hK hJ x
  refine (Finset.sum_le_sum fun x _ => (hf x).sq_lintegral_le).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => sq_nonneg _]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (sq_layer_le (box (2 * M)) (fun j x => jump M w (fun T => gain ν F T) x (2 * 2 ^ j)) J
    (q := q) (by omega) (A := A) (δ := a J * √I) fun x _ => ⟨(hf x).nonneg, le_rfl⟩).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · have hj (j : ℕ) (hj : j ∈ Finset.range J) : a j * ∑ x ∈ box (2 * M),
        jump M w (fun T => gain ν F T) x (2 * 2 ^ j) ^ 2 ≤ (1/2 : ℝ) ^ j * T := by
      have hb : 0 ≤ a j := Real.rpow_nonneg (by positivity) _
      refine (mul_le_mul_of_nonneg_left (hT j (Finset.mem_range.mp hj)) hb).trans ?_
      have h1 : a j * (2 ^ j) ^ p ≤ (1/2 : ℝ) ^ j := by
        have h2 : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        have h3 : a j = (((2:ℝ) ^ j) ^ q)⁻¹ := by
          simp only [a]
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
        rw [h3, one_div, inv_pow, inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv,
          le_div_iff₀ (by positivity), ← pow_succ]
        exact pow_le_pow_right₀ h2 hq
      have h4 := mul_le_mul_of_nonneg_right h1 hT0
      linarith only [h4]
    have h5 : ∑ j ∈ Finset.range J, (1/2 : ℝ) ^ j ≤ 2 :=
      (summable_geometric_two.sum_le_tsum _ fun j _ => by positivity).trans_eq tsum_geometric_two
    have h6 := (Finset.sum_le_sum hj).trans_eq (Finset.sum_mul _ _ _).symm
    have h7 := mul_le_mul_of_nonneg_right h5 hT0
    linarith only [h6, h7]
  · rw [mul_pow, Real.sq_sqrt hI, ← mul_assoc]
    exact hδ

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
