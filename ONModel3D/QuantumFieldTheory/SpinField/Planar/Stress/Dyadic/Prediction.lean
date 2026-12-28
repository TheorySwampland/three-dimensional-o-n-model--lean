module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Projection of the change of lattice scale

We compare the true response at two lattice lengths using the same
coefficient functional, evaluated at the larger length. Slow variation
then moves the factor back to the smaller length. This is the passage
from (2) to (3) in `xy-stress/unit.md`.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open scoped Topology

/-- Divide a true lattice response, including its cell scale, by minus
the cube of its reference length. -/
def responseTemplate (T : ℕ → Observable) (n : ℕ) : Observable :=
  (-((n : ℝ) ^ 3)⁻¹) • T n

theorem responseTemplate_dependsOn {T : ℕ → Observable} {n r : ℕ}
    (h : DependsOn (T n) (box r : Set Site)) :
    DependsOn (responseTemplate T n) (box r : Set Site) := by
  intro σ τ eq
  simp only [responseTemplate, Pi.smul_apply, h eq]

theorem responseTemplate_scale (T : ℕ → Observable) {n : ℕ} (hn : 0 < n) :
    (-(n : ℝ) ^ 3) • responseTemplate T n = T n := by
  rw [responseTemplate, smul_smul, neg_mul_neg, mul_inv_cancel₀ (by positivity), one_smul]

theorem responseTemplate_prediction (T : ℕ → Observable) {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (n : ℝ) ^ 3 * prediction (responseTemplate T n) r = prediction (T n) r := by
  rw [← responseTemplate_scale T hn, prediction_smul, abs_neg, abs_of_nonneg (by positivity)]

/-- The comparison inside the prediction at radius `m` uses precisely
the ratio of cell volumes. -/
theorem responseTemplate_change (T : ℕ → Observable) {n m : ℕ} (hm : 0 < m) :
    (m : ℝ) ^ 3 * prediction (responseTemplate T m - responseTemplate T n) m =
      prediction (T m - ((m : ℝ) / n) ^ 3 • T n) m := by
  have he : (-(m : ℝ) ^ 3) • responseTemplate T n = ((m : ℝ) / n) ^ 3 • T n := by
    rw [responseTemplate, smul_smul, neg_mul_neg, div_pow, div_eq_mul_inv]
  rw [← he, ← responseTemplate_scale T hm, ← smul_sub, prediction_smul,
    abs_neg, abs_of_nonneg (by positivity)]

/-- A common bound for a coefficient functional on one cubic type.
The domain can be bounded admissible observables or the integrable
extension on finite supports. -/
structure HasDualBound (P : Observable → Prop) (L : Observable → ℝ) (w : ℕ → ℝ) : Prop where
  subtraction : ∀ X Y, P X → P Y → P (X - Y) ∧ L (X - Y) = L X - L Y
  estimate : ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ X, P X →
    DependsOn X (box n : Set Site) → |L X| * w n ≤ A * ((n : ℝ) ^ 3 * prediction X n)

namespace HasDualBound

variable {P : Observable → Prop} {L : Observable → ℝ} {w : ℕ → ℝ} {T : ℕ → Observable}

theorem of_calibrated {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Δ B : ℝ} {z : Spacing → Spacing} {D : Calibration} (h : Calibrated ν Δ B z D)
    (p : Part) (hb : ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ X, Admissible p X →
      DependsOn X (box n : Set Site) →
        |D.coefficient p X| * D.factor p n ≤ A * ((n : ℝ) ^ 3 * prediction X n)) :
    HasDualBound (Admissible p) (D.coefficient p) (D.factor p) := by
  obtain ⟨_, _, hd⟩ := h
  refine ⟨fun X Y hX hY => ⟨hX.sub hY, ?_⟩, hb⟩
  have hlin := (hd p).2.2.2.2.2.2.1 X Y hX hY 1 (-1)
  simpa only [one_smul, neg_one_smul, one_mul, neg_one_mul, sub_eq_add_neg] using hlin

/-- The diagonal term in (3) follows from the single-radius true prediction. -/
theorem bounded (hd : HasDualBound P L w) (hw : ∀ n, 0 < w n)
    (hP : ∀ᶠ n in atTop, P (responseTemplate T n))
    (hs : ∀ᶠ n in atTop, DependsOn (T n) (box n : Set Site))
    (hT : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, prediction (T n) n ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, |L (responseTemplate T n) * w n| ≤ C := by
  obtain ⟨A, hA, ha⟩ := hd.estimate
  obtain ⟨C, hC, hc⟩ := hT
  refine ⟨A * C, mul_pos hA hC, ?_⟩
  filter_upwards [ha, hP, hs, hc, eventually_gt_atTop 0] with n hn hp hs' hc' hn'
  rw [abs_mul, abs_of_pos (hw n)]
  have h := hn _ hp (responseTemplate_dependsOn hs')
  rw [responseTemplate_prediction T hn'] at h
  exact h.trans (mul_le_mul_of_nonneg_left hc' hA.le)

/-- Apply the dual bound at the larger length and transport the positive
factor back using the uniform estimate over a full doubling interval. -/
theorem adjacent (hd : HasDualBound P L w) (hw : ∀ n, 0 < w n) (hslow : Slow w)
    (hP : ∀ᶠ n in atTop, P (responseTemplate T n))
    (hs : ∀ᶠ n in atTop, DependsOn (T n) (box n : Set Site))
    {e : ℕ → ℝ}
    (hT : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2 * n →
      prediction (T m - ((m : ℝ) / n) ^ 3 • T n) m ≤ C * e n) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ m, n ≤ m → m ≤ 2 * n →
      |L (responseTemplate T m) - L (responseTemplate T n)| * w n ≤ B * e n := by
  obtain ⟨A, hA, ha⟩ := hd.estimate
  obtain ⟨C, hC, hc⟩ := hT
  refine ⟨2 * (A * C), by positivity, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.mpr ha, eventually_forall_ge_atTop.mpr hP,
    eventually_forall_ge_atTop.mpr hs, hc, hslow.backward hw one_pos, eventually_gt_atTop 0]
    with n hn hp hs' hc' hw' hn' m hnm hm
  obtain ⟨hsub, he⟩ := hd.subtraction _ _ (hp m hnm) (hp n le_rfl)
  have hdep : DependsOn (responseTemplate T m - responseTemplate T n) (box m : Set Site) := by
    intro σ τ eq
    simp only [Pi.sub_apply, responseTemplate_dependsOn (hs' m hnm) eq,
      dependsOn_box_mono hnm (responseTemplate_dependsOn (hs' n le_rfl)) eq]
  have hd' := hn m hnm _ hsub hdep
  rw [he, responseTemplate_change T (hn'.trans_le hnm)] at hd'
  have hb := hw' m hnm hm
  rw [Real.rpow_one] at hb
  calc
    _ ≤ |L (responseTemplate T m) - L (responseTemplate T n)| * (2 * w m) :=
      mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ ≤ 2 * (A * (C * e n)) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (hd'.trans (mul_le_mul_of_nonneg_left (hc' _ hnm hm) hA.le)) zero_le_two
    _ = _ := by rw [mul_assoc, mul_assoc]

end HasDualBound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
