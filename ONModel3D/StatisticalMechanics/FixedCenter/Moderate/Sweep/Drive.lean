module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Turn
import ONModel3D.StatisticalMechanics.ExternalField.Decay.Rotation
import Mathlib.Tactic.Ring

/-! The two integrations by parts in one outer coordinate of a finite spin system with a
field along the first axis of the plane, moderate.md, section 四, before the readings in
the plane are replaced by their conditional means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open LayerBridge.Capacity (Changes turn_other hasDerivAt_turn_coord changes_transverse)
open Large.Plane (Visible energy magnet split)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J : E → ℝ} {h s : I → ℝ} {κ : I × Residual a b}
  {φ φ' : Table I (Residual a b) → ℝ}

section Derivative

omit [Fintype E] in
theorem changes_easing (hc : c = a ∨ c = b) (s : I → ℝ) (κ : I × Residual a b) :
    Changes c κ.2.val (Pi.single κ.1 1) (easing a b s)
      (fun σ => -((σ κ.1).val c * (2 * s κ.1 * outer a b σ κ))) := by
  have hne (l : Residual a b) : l.val ≠ c := by
    rcases hc with rfl | rfl
    exacts [l.property.1, l.property.2]
  intro t σ
  have hd := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (HasDerivAt.fun_sum
    (u := Finset.univ) fun (k : Residual a b) _ => (hasDerivAt_turn_coord c κ.2.val k.val
      (Pi.single κ.1 1) t σ i).fun_pow 2).const_mul (s i)).fun_neg
  refine hd.congr_deriv (congrArg Neg.neg ?_)
  rw [Finset.sum_eq_single κ.1 (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp),
    Finset.sum_eq_single κ.2 (fun k _ hk => by
      rw [ExternalField.Decay.generator_apply (hne κ.2).symm, ite_eq_right
        (fun h => hk (Subtype.ext h)), ite_eq_right (hne k)]
      ring) (by simp),
    ExternalField.Decay.generator_apply (hne κ.2).symm, ite_eq_left rfl, Pi.single_eq_same]
  simp only [outer]
  ring

theorem changes_energy (hc : c = a ∨ c = b) {f : ℝ}
    (hf : Changes c κ.2.val (Pi.single κ.1 1) (projection h a) fun σ => -(outer a b σ κ * f)) :
    Changes c κ.2.val (Pi.single κ.1 1) (energy a u v J h (easing a b s))
      (drive u v J s a b c κ f) := fun t σ => by
  refine (((changes_link u v J c κ t σ).fun_add (hf t σ)).fun_add
    (changes_easing hc s κ t σ)).congr_deriv ?_
  unfold drive
  ring

omit [Fintype E] in
theorem changes_first (h : I → ℝ) (κ : I × Residual a b) :
    Changes a κ.2.val (Pi.single κ.1 1) (projection h a)
      fun σ => -(outer a b σ κ * h κ.1) := fun t σ => by
  refine (changes_transverse κ.2.property.1.symm _ h t σ).congr_deriv (congrArg Neg.neg ?_)
  rw [projection, Finset.sum_eq_single κ.1 (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
    (by simp), Pi.single_eq_same, one_mul, mul_comm]
  rfl

omit [Fintype E] in
theorem changes_second (hab : a ≠ b) (h : I → ℝ) (κ : I × Residual a b) :
    Changes b κ.2.val (Pi.single κ.1 1) (projection h a)
      fun σ => -(outer a b σ κ * 0) := fun t σ => by
  simp only [projection, turn_other hab κ.2.property.1.symm, mul_zero, neg_zero]
  exact hasDerivAt_const _ _

omit [Fintype I] [Fintype E] in
theorem changes_axis (hc : c = a ∨ c = b) (x : I) (κ : I × Residual a b) :
    Changes c κ.2.val (Pi.single κ.1 1) (fun σ => (σ x).val c)
      fun σ => -(if x = κ.1 then outer a b σ κ else 0) := fun t σ => by
  have hne : κ.2.val ≠ c := by
    rcases hc with rfl | rfl
    exacts [κ.2.property.1, κ.2.property.2]
  refine (hasDerivAt_turn_coord c κ.2.val c (Pi.single κ.1 1) t σ x).congr_deriv ?_
  rw [ExternalField.Decay.generator_apply hne.symm, ite_eq_right hne.symm, ite_eq_left rfl]
  by_cases hx : x = κ.1
  · subst hx
    simp [outer]
  · simp [hx]

end Derivative

section Identity

variable (u v J s) in
/-- The derivative of the visible energy as a function of the table. -/
def slope (κ : I × Residual a b) (z : Table I (Residual a b)) : ℝ :=
  ∑ y, link u v J κ.1 y * z (y, κ.2) - 2 * s κ.1 * z κ

theorem mean_first (hs : Smooth κ φ φ') :
    mean (energy a u v J h (easing a b s)) (fun σ => (σ κ.1).val a * φ' (outer a b σ) +
      φ (outer a b σ) * ((σ κ.1).val a * slope u v J s κ (outer a b σ) -
        outer a b σ κ * (∑ y, link u v J κ.1 y * (σ y).val a + h κ.1 * 1))) = 0 := by
  have h1 := mean_parts (c := a) (A := fun _ => 1) (A' := fun _ => 0) (.inl rfl) hs
    continuous_const continuous_const (fun t _ => hasDerivAt_const t 1)
    (Large.Plane.continuous_energy (continuous_easing a b s))
    (continuous_drive u v J s κ (h κ.1))
    (changes_energy (u := u) (v := v) (J := J) (.inl rfl) (changes_first h κ))
  refine Eq.trans (congrArg (mean _) (funext fun σ => ?_)) h1
  simp only [drive, slope]
  ring

theorem mean_second (hab : a ≠ b) (hs : Smooth κ φ φ') (x : I) :
    mean (energy a u v J h (easing a b s)) (fun σ =>
      ((σ x).val a * (σ κ.1).val a - (σ x).val b * (σ κ.1).val b) * φ' (outer a b σ) +
      φ (outer a b σ) * (((σ x).val a * (σ κ.1).val a - (σ x).val b * (σ κ.1).val b) *
          slope u v J s κ (outer a b σ) -
        outer a b σ κ * (∑ y, link u v J κ.1 y *
          ((σ x).val a * (σ y).val a - (σ x).val b * (σ y).val b) + h κ.1 * (σ x).val a))) = 0 := by
  have ho : Continuous fun σ : I → Spin N => outer a b σ κ := continuous_axis κ.1 κ.2.val
  have hA' : Continuous fun σ : I → Spin N => -(if x = κ.1 then outer a b σ κ else 0) := by
    split_ifs
    exacts [ho.neg, continuous_const]
  have hH := Large.Plane.continuous_energy (a := a) (u := u) (v := v) (J := J) (h := h)
    (continuous_easing a b s)
  have h1 := mean_parts (c := a) (.inl rfl) hs (continuous_axis x a) hA'
    (changes_axis (.inl rfl) x κ) hH (continuous_drive u v J s κ (h κ.1))
    (changes_energy (u := u) (v := v) (J := J) (.inl rfl) (changes_first h κ))
  have h2 := mean_parts (c := b) (.inr rfl) hs (continuous_axis x b) hA'
    (changes_axis (.inr rfl) x κ) hH (continuous_drive u v J s κ 0)
    (changes_energy (u := u) (v := v) (J := J) (.inr rfl) (changes_second hab h κ))
  have hc (c : Fin N) (f : ℝ) := ((((calm_continuous hA').mul (calm_outer hs.tame)).add
    ((calm_continuous (continuous_axis x c)).mul ((calm_continuous (continuous_axis κ.1 c)).mul
      (calm_outer hs.tame')))).add (((calm_continuous (continuous_axis x c)).mul
        (calm_outer hs.tame)).mul (calm_continuous (continuous_drive (c := c) u v J s κ f))))
  have := Record.law_probability hH
  rw [Record.mean_eq_integral] at h1 h2
  have h3 := integral_sub (hc a (h κ.1)).integrable (hc b 0).integrable
    (μ := Record.law (energy a u v J h (easing a b s)))
  rw [h1, h2, sub_zero] at h3
  rw [Record.mean_eq_integral]
  refine Eq.trans (congrArg (integral _) (funext fun σ => ?_)) h3
  have hl : ∑ y, link u v J κ.1 y * ((σ x).val a * (σ y).val a - (σ x).val b * (σ y).val b) =
      (σ x).val a * ∑ y, link u v J κ.1 y * (σ y).val a -
        (σ x).val b * ∑ y, link u v J κ.1 y * (σ y).val b := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [drive, slope, hl]
  ring

end Identity

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
