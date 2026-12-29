module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Reconstruct
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Cost
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A polynomial moment bound on a local energy also bounds its log
remainder, and hence the canonical shell function. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset MeasureTheory Reference
open Meet.Reading (project positive)
open Meet.Taylor (loss table)
open Real (log)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {κ : ℝ} {W V S : Finset Site}

theorem remainder_cost (hκ : 0 < κ) {D : ℝ} (hD : 0 < D) (a k : ℕ) :
    ∃ B ≥ D, ∃ b : ℕ, ∀ {A : Type} [Fintype A] [MeasurableSpace A]
      [MeasurableSingletonClass A] {p : Letters A} (hp : Lower p κ) {m n : ℕ},
      m ≤ n → ∀ F : (↥(box n) → A) → ℝ,
        (table p (positive hp hκ) (box n)).mean (fun y => |F y|^k) ≤ D*(1+(n:ℝ))^a →
        (table p (positive hp hκ) (box n)).mean
            (fun y => |remainder p (box n) F y|^k) ≤ B*(1+(n:ℝ))^b ∧
          loss κ (box m) ≤ B*(1+(n:ℝ))^b := by
  let L := 2 + 8*|log κ|
  let B := D + L + 2^(k-1)*(L^k + D)
  have hL : 0 < L := by unfold L; positivity
  have hB : 0 ≤ (2:ℝ)^(k-1)*(L^k+D) := by positivity
  let b := a + 3*(k+1)
  refine ⟨B,by unfold B; linarith only [hL,hB],b,?_⟩
  intro A _ _ _ p hp m n hm F hF
  let R := 1+(n:ℝ)
  let q := table p (positive hp hκ) (box n)
  have hR : 1 ≤ R := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hR' := zero_le_one.trans hR
  have hn : loss κ (box n) ≤ L*R^3 := Variation.loss_bound κ n
  have ht (y) : |log (entries p (box n) y)| ≤ L*R^3 := by
    obtain ⟨hl,hu⟩ := Meet.Taylor.floor_log hκ hp (box n) y
    refine le_trans ?_ hn
    rw [abs_of_nonpos hu]
    unfold loss
    linarith only [hl]
  constructor
  · calc
      _ ≤ q.mean (fun y => 2^(k-1) * ((L*R^3)^k + |F y|^k)) := by
        refine q.mean_mono fun y => ?_
        have hsub := (abs_sub (log (entries p (box n) y)) (F y)).trans
          (add_le_add (ht y) le_rfl)
        exact (pow_le_pow_left₀ (abs_nonneg _) hsub k).trans
          (add_pow_le (by positivity) (abs_nonneg _) k)
      _ ≤ 2^(k-1) * ((L*R^3)^k + D*R^a) := by
        rw [q.mean_const_mul,q.mean_add,q.mean_const]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hF) (by positivity)
      _ ≤ 2^(k-1) * (L^k*R^b + D*R^b) := by
        rw [mul_pow,← pow_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by unfold b; omega)) (by positivity))
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by unfold b; omega)) hD.le)) (by positivity)
      _ = 2^(k-1)*(L^k+D)*R^b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg hD.le hL.le))
        (pow_nonneg hR' _)
  · refine le_trans (Variation.loss_bound κ m) (mul_le_mul
      (show L ≤ B by unfold B; linarith only [hB,hD]) ?_ (by positivity)
      (by unfold B; positivity))
    exact (pow_le_pow_left₀ (by positivity)
      (show 1+(m:ℝ) ≤ R from add_le_add le_rfl (Nat.cast_le.mpr hm)) 3).trans
      (pow_le_pow_right₀ hR (by unfold b; omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
