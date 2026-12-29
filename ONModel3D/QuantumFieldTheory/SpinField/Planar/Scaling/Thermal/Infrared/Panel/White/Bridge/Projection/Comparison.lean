module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Projection.Kernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exterior time penalties preserve the comparison on each graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Projection

open MeasureTheory Finset StatisticalMechanics
open Equator.Window.Bridge
open Equator.Window.Bridge.Transit
open NonGaussian.Bridge NonGaussian.Bridge.Chain
open NonGaussian.Relative (clock)
open Record.Contact (around around_mem)
open scoped ENNReal


variable {Λ : Finset Site} {L : ℕ} {C t : ℝ}

theorem Projects.tilted {L : ℕ} (p : Projects L) (β : Length.Band) (i : ℕ) (z : Site)
    (v : ↥Λ → ℝ) (hn : 0 ≤ v) (hv : ∀ x : ↥Λ, x.val ∈ around z (L*2^i) → v x = 0)
    (k l : Kernel ↥Λ) (c : ℝ≥0∞)
    (hc : ∀ q : ↥Λ → ℝ, 0 ≤ q → q ≤ 1 →
      (∀ x : ↥Λ, x.val ∈ around z (10*2^i) → q x = 1) →
      act k (Z (localGraph β Λ)) q ≤ c * act l (Z (localGraph β Λ)) q) :
    act k (Z (localGraph β Λ) * tilt v) 1 ≤ 4*c * act l (Z (localGraph β Λ) * tilt v) 1 := by
  let u := ENNReal.ofReal (Real.exp (-(∑ x, v x)))
  let H : Reading ↥Λ := fun r => ENNReal.ofReal (Real.exp (∑ x, v x*r x)) * Z (localGraph β Λ) r
  have hm : Measurable H :=
    (measurable_fun_sum _ fun x _ => measurable_const.mul (measurable_pi_apply x)).exp.ennreal_ofReal.mul
      (measurable_Z _)
  have he : Z (localGraph β Λ) * tilt v = fun r => u * H r := by
    funext r
    simp only [Pi.mul_apply,tilt,u,H,mul_sub,mul_one,sum_sub_distrib,neg_sub,
      ← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    rw [mul_comm,sub_eq_add_neg,add_comm]
  rw [he,act_scale _ hm,act_scale _ hm,mul_left_comm (4*c)]
  exact mul_le_mul_right (p β i Λ z v hn hv k l c hc) _


theorem raw_comparison (β : Length.Band) {q : ↥Λ → ℝ} (hn : 0 ≤ q) (hu : q ≤ 1)
    (a b : ↥Λ) (f : Site → ↥Λ) (A B : Finset Site)
    (hq : ∀ x ∈ B, q (f x) = 1) (hc : 0 ≤ C)
    (he : (Thermal.Length.Arrival.visit (localGraph β Λ) q a b (fun x => x.val ∈ A)).toReal ≤
      C * ∫ h, (clock f).spent B h ∂Marked.law (localGraph β Λ) q a b) :
    act (entrance β a b A) (Z (localGraph β Λ)) q ≤ ENNReal.ofReal C * act (payment β a b f B) (Z (localGraph β Λ)) q := by
  have := Marked.law_finite (localGraph β Λ) a b hn
  have hi : Integrable (fun h => (clock f).spent B h * 1) (Marked.law (localGraph β Λ) q a b) := by
    simpa only [Equator.Window.Bridge.Transit.weight,zero_mul,neg_zero,Real.exp_zero] using
      marked_integrable (Marked.law (localGraph β Λ) q a b) (clock f) B B (le_refl (0:ℝ))
  have hp := payment_law β a b hn hu f B hq (F := 1) measurable_const
    (W := fun _ => 1) (fun _ => zero_le_one) (by simp) hi
  simp only [mul_one] at hp
  have h := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_toReal (Thermal.Length.Arrival.visit_finite (localGraph β Λ) hn),
    ENNReal.ofReal_mul hc] at h
  rw [entrance_act,hp,mul_left_comm (ENNReal.ofReal C)]
  exact mul_le_mul_right h _

theorem weighted_comparison (p : Projects L) (β : Length.Band) (i : ℕ) (z : Site)
    (a b : ↥Λ) (f : Site → ↥Λ) (A B S : Finset Site)
    (hf : ∀ x ∈ S, (f x).val = x) (hs : Disjoint S (around z (L*2^i)))
    (ht : 0 ≤ t) (hc : 0 ≤ C)
    (he : ∀ q : ↥Λ → ℝ, 0 ≤ q → q ≤ 1 →
      (∀ x : ↥Λ, x.val ∈ around z (10*2^i) → q x = 1) →
      act (entrance β a b A) (Z (localGraph β Λ)) q ≤ ENNReal.ofReal C * act (payment β a b f B) (Z (localGraph β Λ)) q) :
    (∫ h in touches A, Equator.Window.Bridge.Transit.weight (clock f) S t h ∂Occupation.law (localGraph β Λ) a b) ≤
      4*C * marked (Occupation.law (localGraph β Λ) a b) (clock f) S B t := by
  let μ := Occupation.law (localGraph β Λ) a b
  have hm := measurable_tilt (fee (Λ := Λ) S t)
  have hw := fun h => (Equator.Window.Bridge.Transit.weight_pos (clock f) S t h).le
  have he' := tilt_fee f hf t
  have hv : 0 ≤ fee (Λ := Λ) S t := fun x => by
    change 0 ≤ if x.val ∈ S then t else 0
    split <;> order
  have hd : ∀ x : ↥Λ, x.val ∈ around z (L*2^i) → fee S t x = 0 := by
    intro x hx
    exact ite_eq_right (fun hm => disjoint_left.mp hs hm hx)
  have h := p.tilted β i z _ hv hd _ _ _ he
  rw [entrance_law _ _ _ _ hm hw he' (Equator.Window.Bridge.Transit.weight_integrable μ _ _ ht),
    payment_law _ _ _ zero_le_one le_rfl f B (fun _ _ => rfl) hm hw he'
      (marked_integrable μ _ _ _ ht),mul_left_comm (4*_),
    ENNReal.mul_le_mul_iff_right (Z_pos _ _).ne' (Z_top _ _)] at h
  have hn : 0 ≤ marked μ (clock f) S B t :=
    integral_nonneg fun h => mul_nonneg ((clock f).nonneg _ _) (hw h)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hn)).mp
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4*C),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num only [ENNReal.ofReal_ofNat]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Projection
