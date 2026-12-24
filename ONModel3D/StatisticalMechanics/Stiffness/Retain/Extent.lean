module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Boxes
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Bad
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A path from a given site in the two-step neighbourhood of two random sets is
rarely long, if each set rarely meets many separated boxes. No independence of
the two sets is needed, road.md (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open Scalar (cells Separated spreadCount spreadEnergy badRate badRate_cancel badRate_pos)
open scoped Classical ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {L L₁ L₂ : Ω → Set Site} {r l : ℕ}
  {κ : ℝ} {p : ℝ≥0∞} {x : Site}

/-- Separated boxes of a fixed radius with a bounded inverse-distance energy all
meet the random set with a probability which is exponentially small in their number. -/
def IsThin (Q : Measure Ω) (L : Ω → Set Site) (r : ℕ) (p : ℝ≥0∞) (κ : ℝ) : Prop :=
  ∀ S : Finset Site, Separated r S →
    (∀ x ∈ cells r S, ∑ y ∈ cells r S, (1 + dist x y)⁻¹ ≤ 625 * spreadEnergy * (r:ℝ) ^ 2) →
      Q {ω | ∀ z ∈ S, ∃ x ∈ L ω, x ∈ move z (box r)} ≤ p * ENNReal.ofReal (Real.exp (-(κ * S.card)))

theorem IsThin.univ_le (h : IsThin Q L r p κ) : Q Set.univ ≤ p := by
  have := h ∅ (by simp [Separated]) (by simp [cells])
  simpa using this

/-- The event of a path of extent at least l in the random set which starts at x. -/
def far (D : Ω → Set Site) (x : Site) (l : ℕ) : Set Ω :=
  {ω | x ∈ D ω ∧ ∃ y, (linked (D ω)).Reachable x y ∧ (l:ℝ) ≤ dist x y}

/-- The rate of the stretched exponential at boxes of radius r. -/
def pace (r : ℕ) : ℝ := ((32 * r : ℝ) ^ (1/4 : ℝ))⁻¹

theorem pace_pos (hr : 1 ≤ r) : 0 < pace r := by
  have : (0:ℝ) < r := by exact_mod_cast hr
  unfold pace
  positivity

theorem far_le (h₁ : IsThin Q L₁ (r+2) p κ) (h₂ : IsThin Q L₂ (r+2) p κ) (hr : 1 ≤ r)
    (hκ : 686 * badRate ≤ κ) (x : Site) (l : ℕ) :
    Q (far (fun ω => near (L₁ ω ∪ L₂ ω) 2) x l) ≤
      p * ENNReal.ofReal (6 * Real.exp (-(pace r * (l:ℝ) ^ (1/4 : ℝ)))) := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have hp : pace r * (l:ℝ) ^ (1/4 : ℝ) = (l / (32 * r) : ℝ) ^ (1/4 : ℝ) := by
    rw [pace, Real.div_rpow (Nat.cast_nonneg l) (by positivity)]
    exact (div_eq_inv_mul _ _).symm
  rw [hp]
  rcases lt_or_ge l (2*r) with hl | hl
  · refine (measure_mono (Set.subset_univ _)).trans (h₁.univ_le.trans ?_)
    refine le_mul_of_one_le_right' (ENNReal.one_le_ofReal.mpr ?_)
    have h1 : (l / (32 * r) : ℝ) ^ (1/4 : ℝ) ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ (by norm_num)
      rw [div_le_one (by positivity)]
      have : (l:ℝ) < 2 * r := by exact_mod_cast hl
      linarith only [this, hr0]
    have h2 := Real.exp_le_exp.mpr (neg_le_neg h1)
    have h3 : 1 ≤ 6 * Real.exp (-1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos 1)]
      linarith only [Real.exp_one_lt_d9]
    linarith only [h2, h3]
  obtain ⟨k, F, hk, _, hlk, hcard, hF, hpath⟩ := obstacle_boxes x hr hl
  have hroot : (l / (32 * r) : ℝ) ^ (1/4 : ℝ) ≤ k := by
    have h1 : (l / (32 * r) : ℝ) ≤ (k:ℝ) ^ (4:ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have : (l:ℝ) < 32 * r * k ^ 4 := by exact_mod_cast hlk
      have h4 : ((k:ℝ) ^ (4:ℝ)) = (k:ℝ) ^ 4 := by exact_mod_cast Real.rpow_natCast (k:ℝ) 4
      rw [h4]
      linarith only [this]
    refine (Real.rpow_le_rpow (by positivity) h1 (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul (Nat.cast_nonneg k)]
    norm_num
  let X (L : Ω → Set Site) (S : Finset Site) : Set Ω :=
    {ω | ∀ z ∈ S, ∃ x ∈ L ω, x ∈ move z (box (r+2))}
  have hsub : far (fun ω => near (L₁ ω ∪ L₂ ω) 2) x l ⊆ ⋃ S ∈ F, X L₁ S ∪ X L₂ S := by
    rintro ω ⟨hx, y, hy, hd⟩
    obtain ⟨S, hS, h⟩ := hpath (L₁ ω) (L₂ ω) y hy hx hd
    simp only [Set.mem_iUnion]
    exact ⟨S, hS, h⟩
  have hone {L : Ω → Set Site} (hL : IsThin Q L (r+2) p κ) {S : Finset Site} (hS : S ∈ F) :
      Q (X L S) ≤ p * ENNReal.ofReal (Real.exp (-badRate * k)) := by
    obtain ⟨h1, h2, h3⟩ := hF S hS
    refine (hL S h2 fun u hu => (h3 u hu).trans ?_).trans (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _)
    · rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le (by push_cast; linarith) 2)
        (mul_nonneg (by norm_num) Scalar.spreadEnergy_pos.le)
    · have h1' : (k:ℝ) ≤ 686 * S.card := by exact_mod_cast h1
      have h4 := mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)
      have h5 := mul_le_mul_of_nonneg_left h1' badRate_pos.le
      linarith only [h4, h5]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (2 * (p * ENNReal.ofReal (Real.exp (-badRate * k)))) fun S hS =>
      (measure_union_le _ _).trans ?_).trans ?_))
  · rw [two_mul]
    exact add_le_add (hone h₁ hS) (hone h₂ hS)
  · have hc : ((F.card : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * (spreadCount:ℝ)) ^ k) := by
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      exact_mod_cast hcard
    rw [nsmul_eq_mul]
    refine (mul_le_mul_left hc _).trans ?_
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, mul_left_comm (ENNReal.ofReal 2),
      mul_left_comm, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    rw [mul_left_comm, badRate_cancel]
    have := Real.exp_le_exp.mpr (neg_le_neg hroot)
    have h0 := Real.exp_pos (-(l / (32 * r) : ℝ) ^ (1/4 : ℝ))
    linarith only [this, h0]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
