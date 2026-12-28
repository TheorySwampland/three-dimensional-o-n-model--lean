module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Entrance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the entrance and occupation kernels on an intact inner
box. Projection permits an arbitrary nonnegative exterior penalty.
Increasing the occupation box then gives the protected estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge NonGaussian.Bridge.Chain
open NonGaussian.Relative (clock)
open Record.Contact (around around_mem)
open scoped ENNReal

variable {Λ : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {L : ℕ} {C t : ℝ}

local notation "G" => freeGraph betaChi_pos.le Λ

theorem raw_comparison {q : ↥Λ → ℝ} (hn : 0 ≤ q) (hu : q ≤ 1)
    (a b : ↥Λ) (f : Site → ↥Λ) (A B : Finset Site)
    (hq : ∀ x ∈ B, q (f x) = 1) (hc : 0 ≤ C)
    (he : (Thermal.Length.Arrival.visit G q a b (fun x => x.val ∈ A)).toReal ≤
      C * ∫ h, (clock f).spent B h ∂Marked.law G q a b) :
    act (entrance a b A) (Z G) q ≤ ENNReal.ofReal C * act (payment a b f B) (Z G) q := by
  have := Marked.law_finite G a b hn
  have hi : Integrable (fun h => (clock f).spent B h * 1) (Marked.law G q a b) := by
    simpa only [weight,zero_mul,neg_zero,Real.exp_zero] using
      marked_integrable (Marked.law G q a b) (clock f) B B (le_refl (0:ℝ))
  have hp := payment_law a b hn hu f B hq (F := 1) measurable_const
    (W := fun _ => 1) (fun _ => zero_le_one) (by simp) hi
  simp only [mul_one] at hp
  have h := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_toReal (Thermal.Length.Arrival.visit_finite G hn),
    ENNReal.ofReal_mul hc] at h
  rw [entrance_act,hp,mul_left_comm (ENNReal.ofReal C)]
  exact mul_le_mul_right h _

theorem weighted_comparison (p : Projection L) (i : ℕ) (z : Site)
    (a b : ↥Λ) (f : Site → ↥Λ) (A B S : Finset Site)
    (hf : ∀ x ∈ S, (f x).val = x) (hs : Disjoint S (around z (L*2^i)))
    (ht : 0 ≤ t) (hc : 0 ≤ C)
    (he : ∀ q : ↥Λ → ℝ, 0 ≤ q → q ≤ 1 →
      (∀ x : ↥Λ, x.val ∈ around z (10*2^i) → q x = 1) →
      act (entrance a b A) (Z G) q ≤ ENNReal.ofReal C * act (payment a b f B) (Z G) q) :
    (∫ h in touches A, weight (clock f) S t h ∂Occupation.law G a b) ≤
      4*C * marked (Occupation.law G a b) (clock f) S B t := by
  let μ := Occupation.law G a b
  have hm := measurable_tilt (fee (Λ := Λ) S t)
  have hw := fun h => (weight_pos (clock f) S t h).le
  have he' := tilt_fee f hf t
  have hv : 0 ≤ fee (Λ := Λ) S t := fun x => by
    change 0 ≤ if x.val ∈ S then t else 0
    split <;> order
  have hd : ∀ x : ↥Λ, x.val ∈ around z (L*2^i) → fee S t x = 0 := by
    intro x hx
    exact ite_eq_right (fun hm => disjoint_left.mp hs hm hx)
  have h := p.tilted i z _ hv hd _ _ _ he
  rw [entrance_law _ _ _ hm hw he' (weight_integrable μ _ _ ht),
    payment_law _ _ zero_le_one le_rfl f B (fun _ _ => rfl) hm hw he'
      (marked_integrable μ _ _ _ ht),mul_left_comm (4*_),
    ENNReal.mul_le_mul_iff_right (Z_pos _ _).ne' (Z_top _ _)] at h
  have hn : 0 ≤ marked μ (clock f) S B t :=
    integral_nonneg fun h => mul_nonneg ((clock f).nonneg _ _) (hw h)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hn)).mp
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4*C),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num only [ENNReal.ofReal_ofNat]
  exact h

theorem protected_of_projection (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hL : 10 ≤ L) (p : Projection L) : ∃ K : ℝ, 0 < K ∧ Protected ν L K := by
  obtain ⟨K,hK,hit⟩ := time_hit hν ht
  refine ⟨4*K,by positivity,?_⟩
  intro i Λ U z f hf hv a b ha hb t hn μ V
  let W := around z (10*2^i)
  let A := around z (2^i)
  have hw : W ⊆ V := by
    intro x hx
    rw [around_mem]
    exact (around_mem.mp hx).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hL))
  have he : ∀ x ∈ W, (f x).val = x := fun x hx => hf x (hv (hw hx))
  have hp := Mesh.unit_pos hν (s := 2^i) (Nat.one_le_iff_ne_zero.mpr (by positivity))
  let C := K / Mesh.unit ν (2^i)
  have hc : 0 ≤ C := div_nonneg hK.le hp.le
  have h : (∫ h in touches A, weight (clock f) (U \ V) t h ∂μ) ≤
      4*C * marked μ (clock f) (U \ V) W t := by
    refine weighted_comparison p i z a b f A W _ (fun x hx => hf x (mem_sdiff.mp hx).1)
      sdiff_disjoint hn hc ?_
    intro q hq hu ho
    refine raw_comparison hq hu _ _ _ _ _ (fun x hx => ho (f x) (by rwa [he x hx])) hc ?_
    rw [show C = K / Mesh.unit ν (2^i) from rfl,div_mul_eq_mul_div,le_div_iff₀ hp]
    exact hit i q z hq hu ho f he a b (fun h => ha (hw h)) (fun h => hb (hw h))
  have hu : (∫ h in touches A, weight (clock f) U t h ∂μ) ≤
      (∫ h in touches A, weight (clock f) (U \ V) t h ∂μ) :=
    integral_mono (weight_integrable _ _ _ hn) (weight_integrable _ _ _ hn)
      (fun h => Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (Mesh.spent_mono _ _ sdiff_subset) hn)))
  have hm : marked μ (clock f) (U \ V) W t ≤ marked μ (clock f) (U \ V) V t :=
    integral_mono (marked_integrable _ _ _ _ hn) (marked_integrable _ _ _ _ hn)
      (fun h => mul_le_mul_of_nonneg_right (Mesh.spent_mono _ _ hw) (weight_pos ..).le)
  refine (mul_le_mul_of_nonneg_left (hu.trans h) hp.le).trans ?_
  rw [← mul_assoc,mul_left_comm _ 4,show C = K / Mesh.unit ν (2^i) from rfl,
    mul_div_cancel₀ _ hp.ne']
  exact mul_le_mul_of_nonneg_left hm (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
