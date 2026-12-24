module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Gap
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Transverse
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Identity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The power bound for the magnetization on dyadic tori,
uniform-phase-diagram/ordering/bubble.md, (1), (3) and lines 49–80. The
variance of the projected squares and the product of two transverse pairs
enter as two finite-volume bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

open MeasureTheory Filter LeeYang PhaseDiagram
open scoped Topology
open QuantumFieldTheory.SpinField.Critical.Activation (total continuous_total)

variable {N : ℕ+} {β : ℝ}

/-- The variance of the projected squares is bounded by the mixed readings
for a hidden plane which contains the field. -/
def Projected (β : ℝ) (e b c : Fin N) : Prop :=
  ∀ (k : ℕ) (h : ℝ), 0 < h → h ≤ 1 →
    covariance (tilt β (dyadicProjection k) e h) (square c) (square c) ≤
      4 * mean (tilt β (dyadicProjection k) e h)
        (debt e b Prod.fst (target (dyadicProjection k)) (fun _ => β) fun _ => h)

/-- Four transverse readings are bounded by the square of the two-point function. -/
def Paired (β : ℝ) (e b c : Fin N) : Prop :=
  ∀ (k : ℕ) (h : ℝ), 0 < h → h ≤ 1 → ∀ i j : DyadicTorus k,
    mean (tilt β (dyadicProjection k) e h) (quadruple c b i j) ≤
      pair β (dyadicProjection k) e c h (j - i) ^ 2

variable {e b c : Fin N}

theorem variance_square_le (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hbe : e ≠ b) (hcb : c ≠ b) (hce : c ≠ e)
    (hP : Projected β e b c) (hQ : Paired β e b c) (k : ℕ) {h r : ℝ} (hh : 0 < h) (h1 : h ≤ 1)
    (hr : 0 < r) (hs : h * ∑ x, pair β (dyadicProjection k) e c h x ^ 2 ≤ 2 * r^9) :
    covariance (tilt β (dyadicProjection k) e h) (square c) (square c) ≤
      4 * r / h * Fintype.card (DyadicTorus k) := by
  have h2 : h * ∑ i, ∑ j, mean (tilt β (dyadicProjection k) e h) (quadruple c b i j) ≤
      2 * r^9 * Fintype.card (DyadicTorus k) := by
    have h3 : ∑ i, ∑ j, mean (tilt β (dyadicProjection k) e h) (quadruple c b i j) ≤
        Fintype.card (DyadicTorus k) * ∑ x, pair β (dyadicProjection k) e c h x ^ 2 := by
      calc
        _ ≤ ∑ i : DyadicTorus k, ∑ j, pair β (dyadicProjection k) e c h (j - i) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hQ k h hh h1 i j
        _ = ∑ _i : DyadicTorus k, ∑ x, pair β (dyadicProjection k) e c h x ^ 2 :=
          Finset.sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.subRight i)
            fun x => pair β (dyadicProjection k) e c h x ^ 2
        _ = _ := by simp
    have hc : (0:ℝ) ≤ Fintype.card (DyadicTorus k) := Nat.cast_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_left h3 hh.le, mul_le_mul_of_nonneg_right hs hc]
  have h4 := mean_debt_le (I := DyadicTorus k) (u := Prod.fst) (v := target (dyadicProjection k))
    (J := fun _ => β) hN (fun _ => hβ) hh hr hbe hcb hce
      (Plane.split_pair_le (fun _ => hβ) fun _ => hh.le)
        (by simpa only [← tilt_eq_energy] using h2)
  rw [← tilt_eq_energy] at h4
  refine (hP k h hh h1).trans ?_
  have h5 : mean (tilt β (dyadicProjection k) e h)
      (debt e b Prod.fst (target (dyadicProjection k)) (fun _ => β) fun _ => h) ≤
        r * Fintype.card (DyadicTorus k) / h := by
    rw [le_div_iff₀ hh, mul_comm]
    exact h4
  calc
    _ ≤ 4 * (r * Fintype.card (DyadicTorus k) / h) := by gcongr
    _ = _ := by ring

theorem gap_slope_le (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hbe : e ≠ b) (hcb : c ≠ b) (hce : c ≠ e)
    (hP : Projected β e b c) (hQ : Paired β e b c) (k : ℕ) {h r m : ℝ} (hh : 0 < h) (h1 : h ≤ 1)
    (hr : 0 < r) (hs : h * ∑ x, pair β (dyadicProjection k) e c h x ^ 2 ≤ 2 * r^9)
    (hm : level β (dyadicProjection k) e h ≤ m) (hm0 : 0 ≤ m) :
    -((N:ℕ) / Fintype.card (DyadicTorus k) *
      covariance (tilt β (dyadicProjection k) e h) (square c) (total e)) ≤
        2 * (N:ℕ) * Real.sqrt (r * m) / h := by
  let V : ℝ := Fintype.card (DyadicTorus k)
  have hV : 0 < V := Nat.cast_pos.mpr (Fintype.card_pos (α := DyadicTorus k))
  let H := tilt β (dyadicProjection k) e h
  have h2 := variance_square_le hN hβ hbe hcb hce hP hQ k hh h1 hr hs
  have h3 : covariance H (total e) (total e) ≤ V * (m / h) :=
    (variance_total_le β (dyadicProjection k) hβ hce hh).trans (by gcongr)
  have h4 := covariance_sq_le (continuous_tilt β (dyadicProjection k) e h)
    (continuous_square (T := DyadicTorus k) c) (continuous_total e (DyadicTorus k))
  have h5 : covariance H (square c) (total e) ^ 2 ≤ (2 * V * Real.sqrt (r * m) / h)^2 := by
    refine (h4.trans (mul_le_mul h2 h3
      (LayerBridge.Capacity.variance_nonneg (continuous_tilt _ _ _ _) (continuous_total _ _))
        (by positivity))).trans_eq ?_
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    change 4 * r / h * V * (V * (m / h)) = _
    field_simp
    ring
  have h6 := abs_le_of_sq_le_sq h5 (by positivity)
  calc
    _ = (N:ℕ) / V * -covariance H (square c) (total e) := by ring
    _ ≤ (N:ℕ) / V * (2 * V * Real.sqrt (r * m) / h) := by
      refine mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp h6).1]) (by positivity)
    _ = _ := by field_simp

/-- The increase of the gap between two positive fields. -/
theorem gap_increase (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hbe : e ≠ b) (hcb : c ≠ b) (hce : c ≠ e)
    (hP : Projected β e b c) (hQ : Paired β e b c) {K : ℝ} (hK : 0 < K) (k : ℕ)
    (hsum : ∀ h : ℝ, 0 < h → ∑ x, pair β (dyadicProjection k) e c h x ^ 2 ≤
        K * (Real.sqrt (level β (dyadicProjection k) e h / h) +
          (level β (dyadicProjection k) e h / h)^2 / Fintype.card (DyadicTorus k)))
    {s h m : ℝ} (hs : 0 < s) (hsh : s ≤ h) (h1 : h ≤ 1) (hm : level β (dyadicProjection k) e h = m)
    (hm0 : 0 < m) (hv : 1 / (s * Fintype.card (DyadicTorus k)) ≤ Real.sqrt (s * m)) :
    gap β (dyadicProjection k) e c h ≤ gap β (dyadicProjection k) e c s +
      72 * (N:ℕ) * K^(1/18:ℝ) * m^(19/36:ℝ) * h^(1/36:ℝ) := by
  let V : ℝ := Fintype.card (DyadicTorus k)
  have hV : 0 < V := Nat.cast_pos.mpr (Fintype.card_pos (α := DyadicTorus k))
  let D := 2 * (N:ℕ) * K^(1/18:ℝ) * m^(19/36:ℝ)
  have hD : 0 ≤ D := by positivity
  let p := dyadicProjection k
  have hslope (t : ℝ) (ht : t ∈ Set.Icc s h) :
      -((N:ℕ) / Fintype.card (DyadicTorus k) *
        covariance (tilt β p e t) (square c) (total e)) ≤ D * t^(-(35/36):ℝ) := by
    have ht0 : 0 < t := hs.trans_le ht.1
    let l := level β p e t
    have hl : l ≤ m := (level_mono p β e ht.2).trans_eq hm
    have hl0 : 0 ≤ l := by
      have := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => pair_nonneg β p hβ hce ht0 x
      rw [sum_pair β p hce ht0] at this
      have h2 := mul_nonneg this ht0.le
      rwa [div_mul_cancel₀ _ ht0.ne'] at h2
    let r := K^(1/9:ℝ) * (t * m)^(1/18:ℝ)
    have hr : 0 < r := by positivity
    have hr9 : r^9 = K * Real.sqrt (t * m) := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hK.le, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
      norm_num
    have hq : t * ∑ x, pair β p e c t x ^ 2 ≤ 2 * r^9 := by
      have h3 := mul_le_mul_of_nonneg_left (hsum t ht0) ht0.le
      have h4 : t * Real.sqrt (l / t) ≤ Real.sqrt (t * m) := by
        rw [← Real.sqrt_sq ht0.le, ← Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0.le]
        apply Real.sqrt_le_sqrt
        have : t^2 * (l / t) = t * l := by field_simp
        rw [this]
        gcongr
      have h5 : t * ((l / t)^2 / V) ≤ Real.sqrt (t * m) := by
        have h6 : t * ((l / t)^2 / V) ≤ 1 / (s * V) := by
          have hl1 : l^2 ≤ 1 := pow_le_one₀ hl0 (level_le_one p β e t)
          have : t * ((l / t)^2 / V) = l^2 / (t * V) := by field_simp
          rw [this]
          exact div_le_div₀ zero_le_one hl1 (by positivity)
            (mul_le_mul_of_nonneg_right ht.1 hV.le)
        refine h6.trans (hv.trans (Real.sqrt_le_sqrt ?_))
        exact mul_le_mul_of_nonneg_right ht.1 hm0.le
      rw [hr9]
      refine h3.trans ?_
      calc
        _ = K * (t * Real.sqrt (l / t) + t * ((l / t)^2 / V)) := by ring
        _ ≤ K * (Real.sqrt (t * m) + Real.sqrt (t * m)) := by gcongr
        _ = _ := by ring
    refine (gap_slope_le hN hβ hbe hcb hce hP hQ k ht0 (ht.2.trans h1) hr hq hl
      hm0.le).trans_eq ?_
    have h7 : Real.sqrt (r * m) = K^(1/18:ℝ) * (t^(1/36:ℝ) * m^(19/36:ℝ)) := by
      have h8 : r * m = (K^(1/18:ℝ) * (t^(1/36:ℝ) * m^(19/36:ℝ)))^2 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul hK.le, ← Real.rpow_mul ht0.le, ← Real.rpow_mul hm0.le]
        simp only [r]
        rw [Real.mul_rpow ht0.le hm0.le, mul_assoc, mul_assoc]
        have h9 : m^(1/18:ℝ) * m = m^((19/36:ℝ) * (2:ℕ)) := by
          rw [← Real.rpow_add_one hm0.ne']
          norm_num
        rw [h9]
        norm_num
      rw [h8, Real.sqrt_sq (by positivity)]
    have h10 : t^(1/36:ℝ) / t = t^(-(35/36):ℝ) := by
      rw [← Real.rpow_sub_one ht0.ne']
      norm_num
    rw [h7]
    simp only [D]
    rw [← h10]
    ring
  let F (t : ℝ) := gap β p e c t - 36 * D * t^(1/36:ℝ)
  have hF (t : ℝ) (ht : t ∈ Set.Icc s h) : HasDerivAt F
      (-((N:ℕ) / Fintype.card (DyadicTorus k) * covariance (tilt β p e t) (square c) (total e)) -
        D * t^(-(35/36):ℝ)) t := by
    have ht0 : 0 < t := hs.trans_le ht.1
    refine ((gap_deriv p hce t).sub
      ((Real.hasDerivAt_rpow_const (p := (1/36:ℝ)) (Or.inl ht0.ne')).const_mul
        (36 * D))).congr_deriv ?_
    rw [show (1/36:ℝ) - 1 = -(35/36) by norm_num]
    ring
  have hanti : AntitoneOn F (Set.Icc s h) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s h)
      (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hF t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [(hF t (interior_subset ht)).deriv]
    exact sub_nonpos.mpr (hslope t (interior_subset ht))
  have hle := hanti (Set.left_mem_Icc.mpr hsh) (Set.right_mem_Icc.mpr hsh) hsh
  have h0 : 0 ≤ 36 * D * s^(1/36:ℝ) := by positivity
  simp only [F] at hle
  calc
    _ ≤ gap β p e c s + 36 * D * h^(1/36:ℝ) := by linarith
    _ = _ := by
      simp only [D]
      ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
end
