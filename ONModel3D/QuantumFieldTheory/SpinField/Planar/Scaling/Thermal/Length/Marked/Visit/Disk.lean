module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit.Join

/-! Successive physical annuli have geometrically increasing time
budgets. Sum the clock in quadratic mean, keeping the price of the
fixed remote spin unchanged through the recursion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit

open NonGaussian NearLeg Bridge StatisticalMechanics.PhaseDiagram XY
open Collision.Fusion (A)
open Current.Twist.Row
open Relative (duration duration_eq)
open Critical (mem_box_norm)

variable {ρ : ℝ}

private theorem step (β : Band) (ρ : ℝ) (i : ℕ) :
    duration (freeState β) ρ i ≤ ((2 : ℝ) ^ (3 - ρ))⁻¹ * duration (freeState β) ρ (i + 1) := by
  rw [le_inv_mul_iff₀ (by positivity), duration_eq, duration_eq, pow_succ,
    Real.mul_rpow (by positivity) (by norm_num)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (budget_mono (freeState β) ρ (Nat.le_succ i)) (by positivity))
  ring

private theorem bridge (β : Band) {Λ : Finset Site} {R : ℕ} (a b : ↥Λ)
    (hR : 0 < R) (hab : (R : ℝ) ≤ 2 * dist a.val b.val) :
    response (freeGraph (in_band β.property).1.le Λ) 1 b a ≤ factor * A (freeState β) R := by
  rw [response_comm]
  refine (Arrival.response_le _ le_rfl a b).trans
    (Ratio.Window.point_near (Return.Active.band β) hR ?_)
  rw [← dist_eq_norm, dist_comm]
  linarith only [hab, dist_nonneg (x := a.val) (y := b.val)]

theorem disk (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : Band) {Λ : Finset Site} {i R : ℕ} {S : Finset Site}
      (a b : ↥Λ) (P : Site → ↥Λ),
      S ⊆ box (2^i) → (∀ z ∈ S, (P z).val = a.val + z) →
      8 * (2 : ℝ)^i ≤ R → (R : ℝ) ≤ 2 * dist a.val b.val →
      Label.second (freeGraph (in_band β.property).1.le Λ) 1 S P b a ≤
        (C * duration (freeState β) ρ i)^2 * A (freeState β) R := by
  obtain ⟨M, hM, hm⟩ := annulus hρ hρ'
  let q := ((2 : ℝ) ^ (3 - ρ))⁻¹
  have hq : 0 < 1 - q := sub_pos.mpr
    (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (sub_pos.mpr hρ')))
  let C := max (27 * Real.sqrt factor / floor) (M / (1 - q))
  have hC : 0 < C := lt_of_lt_of_le (div_pos hM hq) (le_max_right _ _)
  have h₀ : 27 * Real.sqrt factor ≤ C * floor :=
    (div_le_iff₀ floor_pos).mp (le_max_left _ _)
  have h₁ : C * q + M ≤ C := by
    have h : M ≤ C * (1 - q) := (div_le_iff₀ hq).mp (le_max_right _ _)
    linarith only [h]
  refine ⟨C, hC, ?_⟩
  intro β Λ i R S a b P hs hp hi hab
  let ν := freeState (β : ℝ)
  let G := freeGraph (in_band β.property).1.le Λ
  let d := duration ν ρ
  have hn := Return.Active.band β
  have hR : 0 < R := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hi)
  have hA := hn.A_pos hR
  have hd (k) : 0 < d k := mul_pos (by positivity) (hn.width_pos ρ k)
  induction i generalizing S with
  | zero =>
    rw [pow_zero] at hs
    have h₂ : floor ≤ d 0 := by
      simpa only [d, duration, budget, pow_zero, one_pow, Real.one_rpow, one_mul]
        using floor_le β ρ 0
    refine (initial G P b a hs).trans ((mul_le_mul_of_nonneg_left (bridge β a b hR hab)
      (sq_nonneg _)).trans ?_)
    have hw := pow_le_pow_left₀ (by positivity) (h₀.trans (mul_le_mul_of_nonneg_left h₂ hC.le)) 2
    rw [mul_pow, Real.sq_sqrt factor_pos.le] at hw
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hw hA.le
  | succ i ih =>
    let T := box (2^i)
    have hi' : 8 * (2 : ℝ)^i ≤ R := by
      rw [pow_succ] at hi
      linarith only [hi, show 0 < (2 : ℝ)^i by positivity]
    have hx := ih (S := S ∩ T) Finset.inter_subset_right
      (fun z hz => hp z (Finset.mem_inter.mp hz).1) hi'
    have hlo (z) (hz : z ∈ S \ T) : (2 : ℝ) ^ (i + 1) ≤ 8 * ‖z‖ := by
      have hh := not_le.mp (mt mem_box_norm.mpr (Finset.mem_sdiff.mp hz).2)
      rw [Nat.cast_pow, Nat.cast_two] at hh
      rw [pow_succ]
      linarith only [hh, norm_nonneg z]
    have hy := hm β a b P (Finset.sdiff_subset.trans hs) hlo
      (fun z hz => hp z (Finset.mem_sdiff.mp hz).1) hi hab
    refine (triangle G P b a T (mul_pos hC (hd i)) (mul_pos hM (hd (i+1))) hx hy).trans ?_
    have hw : C * d i + M * d (i + 1) ≤ C * d (i + 1) := by
      refine (add_le_add (mul_le_mul_of_nonneg_left (step β ρ i) hC.le) le_rfl).trans ?_
      rw [← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right h₁ (hd (i+1)).le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (add_nonneg (mul_pos hC (hd _)).le (mul_pos hM (hd _)).le) hw 2) hA.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit
