module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Poincare
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Holder
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The slope of a power of a centred function on a cube, bounded by the Hölder
and Poincaré inequalities. This is the induction step from the endpoint
Gagliardo inequality to all powers below three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {a : Site} {n : ℕ} {Q : Finset Site} {p : ℝ}

theorem sum_bondsIn_fst {F : Site → ℝ} (hF : ∀ x, 0 ≤ F x) :
    ∑ e ∈ bondsIn Q, F e.1 ≤ 3 * ∑ x ∈ Q, F x := by
  rw [sum_bondsIn Q fun e => F e.1]
  refine (Finset.sum_le_card_nsmul _ _ (∑ x ∈ Q, F x) fun i _ => ?_).trans_eq (by simp)
  refine Finset.sum_le_sum fun x _ => ?_
  split
  · exact le_rfl
  · exact hF x

theorem sum_bondsIn_snd {F : Site → ℝ} (hF : ∀ x, 0 ≤ F x) :
    ∑ e ∈ bondsIn Q, F (target e) ≤ 3 * ∑ x ∈ Q, F x := by
  rw [sum_bondsIn Q fun e => F (target e)]
  refine (Finset.sum_le_card_nsmul _ _ (∑ x ∈ Q, F x) fun i _ => ?_).trans_eq (by simp)
  rw [← Finset.sum_filter, ← Finset.sum_image (f := F) (g := fun x : Site => target (x,i))]
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun x _ _ => hF x
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hx).2
  · exact fun x _ y _ h => add_right_cancel h

private theorem power_gap {s t γ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hγ : 1 ≤ γ) :
    |s^γ - t^γ| ≤ γ * (s^(γ-1) + t^(γ-1)) * |s - t| := by
  have key {s t : ℝ} (ht : 0 ≤ t) (h : t ≤ s) :
      |s^γ - t^γ| ≤ γ * (s^(γ-1) + t^(γ-1)) * |s - t| := by
    rcases (ht.trans h).eq_or_lt with hs | hs
    · have : t = s := le_antisymm h (hs ▸ ht)
      simp [this]
    have hb := one_add_mul_self_le_rpow_one_add (s := t/s-1)
      (by linarith [div_nonneg ht hs.le]) hγ
    have hm : t^γ ≤ s^γ := Real.rpow_le_rpow ht h (by linarith)
    have hp := Real.rpow_pos_of_pos hs (γ-1)
    have he : s^γ = s^(γ-1) * s := by rw [Real.rpow_sub_one hs.ne']; field_simp
    rw [show 1 + (t/s-1) = t/s by ring, Real.div_rpow ht hs.le,
      le_div_iff₀ (Real.rpow_pos_of_pos hs γ)] at hb
    have h₁ : (1 + γ*(t/s-1)) * s^γ = s^γ - γ * s^(γ-1) * (s-t) := by
      rw [he]
      field_simp
      ring
    rw [h₁] at hb
    rw [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr h)]
    have h₂ : 0 ≤ γ * t^(γ-1) * (s-t) := mul_nonneg
      (mul_nonneg (by linarith) (Real.rpow_nonneg ht _)) (sub_nonneg.mpr h)
    linarith
  rcases le_total t s with h | h
  · exact key ht h
  · rw [abs_sub_comm, abs_sub_comm s, add_comm (s^(γ-1))]
    exact key hs h

/-- The constant of the Sobolev--Poincaré inequality. -/
def sobolevConst (p : ℝ) : ℝ := 3 + 12*p/(3-p)

theorem sobolevConst_pos (hp : 1 ≤ p) (hp' : p < 3) : 0 < sobolevConst p := by
  have : 0 < 12*p/(3-p) := div_pos (by linarith) (by linarith)
  unfold sobolevConst
  linarith

theorem power_level (hp : 1 ≤ p) (hp' : p < 3) (hn : 0 < n) (u : Site → ℝ) :
    let v := fun x => |u x - mean (cube a n) u|
    let γ := 2*p/(3-p)
    (∑ x ∈ cube a n, v x ^ γ) / n + ∑ e ∈ bondsIn (cube a n), slope (fun x => v x ^ γ) e ≤
      (∑ x ∈ cube a n, v x ^ (3*p/(3-p))) ^ (1-1/p) *
        (sobolevConst p * (∑ e ∈ bondsIn (cube a n), slope u e ^ p) ^ (1/p)) := by
  intro v γ
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h₃ : 0 < 3 - p := by linarith
  have hp₀ : 0 < p := by linarith
  have hv (x : Site) : 0 ≤ v x := abs_nonneg _
  have hγ : 1 ≤ γ := (one_le_div h₃).mpr (by linarith)
  have hγ' : 0 < γ := by linarith
  let X := ∑ x ∈ cube a n, v x ^ (3*p/(3-p))
  let E := ∑ e ∈ bondsIn (cube a n), slope u e ^ p
  have hX : 0 ≤ X := Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hv x) _
  have hE : 0 ≤ E := Finset.sum_nonneg fun e _ => Real.rpow_nonneg (slope_nonneg u e) _
  have hs (e : LatticeBond) : |v (e.1) - v (target e)| ≤ slope u e := by
    rw [abs_sub_comm]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq ?_)
    rw [sub_sub_sub_cancel_right, slope]
  have h₀ (F : LatticeBond → ℝ) (hF : ∀ e, 0 ≤ F e)
      (hb : ∑ e ∈ bondsIn (cube a n), F e ^ (3*p/(3-p)) ≤ 3 * X) :
      ∑ e ∈ bondsIn (cube a n), F e ^ (γ-1) * slope u e ≤ 3 * (X ^ (1-1/p) * E ^ (1/p)) := by
    rcases hp.eq_or_lt with h | h
    · have : γ = 1 := by simp only [γ, ← h]; norm_num
      have he : ∑ e ∈ bondsIn (cube a n), F e ^ (γ-1) * slope u e = E :=
        Finset.sum_congr rfl fun e _ => by rw [this, sub_self, Real.rpow_zero, one_mul, ← h,
          Real.rpow_one]
      rw [he, ← h]
      norm_num
      linarith
    · have hα : 0 < 1 - 1/p := sub_pos.mpr ((div_lt_one hp₀).mpr h)
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_)) ((holder_split hα
        (one_div_pos.mpr hp₀) (by ring) (fun e _ => Real.rpow_nonneg (hF e) (3*p/(3-p)))
        fun e _ => Real.rpow_nonneg (slope_nonneg u e) p).trans ?_)
      · rw [← Real.rpow_mul (hF e), ← Real.rpow_mul (slope_nonneg u e), mul_one_div_cancel hp₀.ne',
          Real.rpow_one]
        congr 2
        simp only [γ]
        field_simp
        ring
      · rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hE _)
        refine (Real.rpow_le_rpow (Finset.sum_nonneg fun e _ => Real.rpow_nonneg (hF e) _) hb
          hα.le).trans ?_
        rw [Real.mul_rpow (by norm_num) hX]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX _)
        refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (y := 1-1/p) (z := 1) ?_).trans_eq
          (Real.rpow_one 3)
        linarith [one_div_pos.mpr hp₀]
  have hP : ∑ x ∈ cube a n, v x ^ γ ≤ X ^ (1-1/p) * (3 * n * E ^ (1/p)) := by
    have hpo : ∑ x ∈ cube a n, v x ^ p ≤ (3*n:ℝ)^p * E := poincare hp hn u
    rcases hp.eq_or_lt with h | h
    · have : γ = 1 := by simp only [γ, ← h]; norm_num
      rw [this, ← h]
      rw [← h] at hpo
      norm_num at hpo ⊢
      exact hpo
    · have hα : 0 < 1 - 1/p := sub_pos.mpr ((div_lt_one hp₀).mpr h)
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) ((holder_split hα
        (one_div_pos.mpr hp₀) (by ring) (fun x _ => Real.rpow_nonneg (hv x) (3*p/(3-p)))
        fun x _ => Real.rpow_nonneg (hv x) p).trans ?_)
      · rw [← Real.rpow_mul (hv x), ← Real.rpow_mul (hv x), mul_one_div_cancel hp₀.ne',
          ← Real.rpow_add_of_nonneg (hv x) (mul_nonneg (div_nonneg (by linarith) h₃.le) hα.le)
            zero_le_one]
        congr 1
        simp only [γ]
        field_simp
        ring
      · refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hX _)
        refine (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hv x) _) hpo
          (one_div_pos.mpr hp₀).le).trans_eq ?_
        rw [Real.mul_rpow (by positivity) hE, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hp₀.ne', Real.rpow_one]
  have hG : ∑ e ∈ bondsIn (cube a n), slope (fun x => v x ^ γ) e ≤
      γ * (6 * (X ^ (1-1/p) * E ^ (1/p))) := by
    calc _ ≤ ∑ e ∈ bondsIn (cube a n), γ * (v e.1 ^ (γ-1) * slope u e +
          v (target e) ^ (γ-1) * slope u e) := Finset.sum_le_sum fun e _ => by
          rw [slope, abs_sub_comm]
          refine (power_gap (hv _) (hv _) hγ).trans ?_
          rw [← add_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (hs e) (mul_nonneg hγ'.le (add_nonneg
            (Real.rpow_nonneg (hv _) _) (Real.rpow_nonneg (hv _) _)))
      _ ≤ _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          refine mul_le_mul_of_nonneg_left ?_ hγ'.le
          have h₁ := h₀ (fun e => v e.1) (fun e => hv _)
            (sum_bondsIn_fst fun x => Real.rpow_nonneg (hv x) _)
          have h₂ := h₀ (fun e => v (target e)) (fun e => hv _)
            (sum_bondsIn_snd fun x => Real.rpow_nonneg (hv x) _)
          linarith
  have hc : sobolevConst p = 3 + 6*γ := by
    simp only [sobolevConst, γ]
    ring
  calc _ ≤ X ^ (1-1/p) * (3 * n * E ^ (1/p)) / n + γ * (6 * (X ^ (1-1/p) * E ^ (1/p))) :=
        add_le_add (div_le_div_of_nonneg_right hP hn'.le) hG
    _ = _ := by
        rw [hc]
        change _ = X ^ (1-1/p) * ((3 + 6*γ) * E ^ (1/p))
        field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
