module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Pendant
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Signal
import Mathlib.Tactic

/-! The old record can be chosen separately at each configuration.
Every transverse test is bounded by a common function of the probe
entropy and the original sampling indicators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

open Information
open Precise (Config)
open Compare (continuous_coordinate abs_coordinate_le leaf continuous_leaf response)
variable [DecidableEq T] {s h β : ℝ} {S : Finset (Vertex T)} {k : ℕ}
local notation "Λ" => DyadicTorus k

open Record (lattice readings continuous_dyadicAction)
variable {p C r : ℝ} {R : ℕ}
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

/-- Common coefficient for the level and error terms. -/
def price (N : ℕ+) (C : ℝ) :=
  3 * response N ^ 2 * (512 * (C + 4)) + 48 +
    12 * (1 + |response N|)^2 + 12 * (4 * Real.exp 4)^2

theorem price_pos (N : ℕ+) (hC : 0 < C) : 0 < price N C := by
  unfold price
  positivity

private theorem level_le (N : ℕ+) (hC : 0 < C) (hR : 0 < R) :
    3 * response N ^ 2 * (256 * (C + 4) * (R:ℝ)^2) + 48 ≤ price N C * R^2 := by
  have hr : (1:ℝ) ≤ R := Nat.one_le_cast.mpr hR
  have hb := one_le_pow₀ hr (n := 2)
  have hd : 3 * response N ^ 2 * (256 * (C + 4)) + 48 ≤ price N C := by
    unfold price
    linarith only [sq_nonneg (1 + |response N|), sq_nonneg (4 * Real.exp 4),
      mul_nonneg (sq_nonneg (response N)) (show 0 ≤ C + 4 by positivity)]
  linarith only [hb, mul_le_mul_of_nonneg_right hd (sq_nonneg (R:ℝ))]

private theorem expense_le (N : ℕ+) (hC : 0 < C) (hp : 0 < p) (hp' : p ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ p) (hh : 0 ≤ h) (hh' : h ≤ p) (R : ℕ)
    (ω : Λ → Bool) {e : ℝ} (he : 0 ≤ e) :
    3 * response N ^ 2 * (512 * (C + 4) * (R:ℝ)^2 * e) +
        12 * ((1 + |response N|)^2 * tickets ω + V * (2 * Real.exp 4 * (h+s))^2) ≤
      price N C * ((R:ℝ)^2 * e + tickets ω + V * p) := by
  have hp0 : 0 ≤ 3 * response N ^ 2 * (512 * (C + 4)) := by positivity
  have ht : 0 ≤ 12 * (1 + |response N|)^2 := by positivity
  have hm : 0 ≤ 12 * (4 * Real.exp 4)^2 := by positivity
  have h1 : 3 * response N ^ 2 * (512 * (C + 4)) ≤ price N C := by
    unfold price
    linarith only [ht, hm]
  have h2 : 12 * (1 + |response N|)^2 ≤ price N C := by
    unfold price
    linarith only [hp0, hm]
  have h3 : 12 * (4 * Real.exp 4)^2 ≤ price N C := by
    unfold price
    linarith only [hp0, ht]
  have h4 : (2 * Real.exp 4 * (h+s))^2 ≤ (4 * Real.exp 4)^2 * p := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (show p^2 ≤ p by nlinarith only [hp, hp']) (sq_nonneg _))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by
      linarith only [mul_le_mul_of_nonneg_left (add_le_add hh' hs') (Real.exp_pos 4).le]) _
  linarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg (R:ℝ)) he),
    mul_le_mul_of_nonneg_right h2 (tickets_nonneg ω),
    mul_le_mul_of_nonneg_right h3 (mul_nonneg (show 0 ≤ V from Nat.cast_nonneg _) hp.le),
    mul_le_mul_of_nonneg_left h4 (show 0 ≤ V from Nat.cast_nonneg _)]

theorem pointwise (hab : a ≠ b) (hp : 0 < p) (hp' : p ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ p) (hh : 0 < h) (hh' : h ≤ p) (hR : 0 < R)
    (hC : 0 < C) (hν : Record.Regular (lattice β a b k s h) (readings hab) C r)
    {ω : Λ → Bool} {S : Finset (Vertex Λ)} (hS : S ⊆ chosen ω) (σ : Config Λ N) :
    let H := dyadicAction β a b k s h
    let B := freshGroup (lattice β a b k s h) (Compare.continuous_coordinate b)
      (amp_bound hR hν (Record.coordinate_mem hab b))
    let E := Precise.record hab (continuous_dyadicAction β a b k s h) S σ
    Bound (high R (transverse hab H S σ)) (price N C * R^2)
      (price N C * ((R:ℝ)^2 * B.entropy E + tickets ω + V * p)) := by
  intro H B E
  have hH := continuous_dyadicAction β a b k s h
  let P := observed hab hH S σ

  have ht : Bound (high R (gram P (foot b)))
      (256 * (C+4) * (R:ℝ)^2) (512 * (C+4) * (R:ℝ)^2 * B.entropy E) :=
    lattice_bound hν hC (Record.coordinate_mem hab b) hR E
  intro I _ Q hQ
  exact Bound.mono (transfer P hR (continuous_tip b) (continuous_foot b) (continuous_noise a b s h S)
    (continuous_remainder a b s h S) (c := response N)
    (fun x τ => by unfold remainder; ring)
    (noise_diagonal hab hH s h S σ) (noise_orthogonal hab β s h S σ)
    (remainder_le hab hs (hs'.trans hp') hh.le (hh'.trans hp') hS) ht)
    (level_le N hC hR)
    (expense_le N hC hp hp' hs hs' hh.le hh' R ω (B.entropy_nonneg E)) Q hQ

theorem crude (hab : a ≠ b) {H : Config Λ N → ℝ} (hH : Continuous H)
    (hR : 0 < R) (S : Finset (Vertex Λ)) (σ : Config Λ N) :
    Bound (high R (transverse hab H S σ)) 0 (4*V) := by
  intro I _ Q hQ
  rw [zero_mul, zero_add]
  refine residual_le (observed hab hH S σ) hR (continuous_tip b) (fun τ => ?_) hQ
  refine (Finset.sum_le_sum (s := Finset.univ) (fun x _ => ?_ :
    ∀ x ∈ Finset.univ, tip b x τ ^ 2 ≤ 1)).trans_eq (by simp)
  exact (sq_le_sq.mpr ((abs_coordinate_le (τ (.inr x)) b).trans (le_abs_self 1))).trans_eq
    (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
