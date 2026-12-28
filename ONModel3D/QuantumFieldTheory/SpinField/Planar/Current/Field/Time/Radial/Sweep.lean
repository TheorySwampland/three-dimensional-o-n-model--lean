module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Weight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! For two spin components the radial density is linear at every
site. Changing the amplitude to the remaining squared radius therefore
turns a sweep into an ordinary holding integral. The identity below also
covers a zero initial radius, without cancelling any radial factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Radial

open Function StatisticalMechanics Stiffness
open NonGaussian.Bridge.Sector (continuous_section update_nonneg update_le)
open FixedCenter.Large.Wick (sweep)
open Trail (Weight Radius lift hold)

variable {I : Type} {q : Radius I} {r : I → ℝ} {t c : ℝ}

/-- Squared radius after a relative contraction by the amplitudes r. -/
def square (q : Radius I) (r : I → ℝ) := fun x => q.val x * (r x)^2

theorem square_one (q : Radius I) : square q 1 = q.val := by
  funext x
  simp [square]

theorem square_mem (q : Radius I) (hr : 0 ≤ r) (hu : r ≤ 1) :
    square q r ∈ Set.Icc (0:I → ℝ) 1 := by
  refine ⟨fun i => mul_nonneg (q.property.1 i) (sq_nonneg _),fun i => ?_⟩
  exact (mul_le_of_le_one_right (q.property.1 i)
    (pow_le_one₀ (hr i) (hu i))).trans (q.property.2 i)

variable [DecidableEq I]

theorem square_update (q : Radius I) (r : I → ℝ) (i : I) (t : ℝ) :
    square q (update r i t) = update (square q r) i (q.val i*t^2) := by
  funext x
  by_cases hx : x = i
  · subst x; simp [square]
  simp [square,hx]

theorem hold_lift (A : Weight I) (i : I) (hr : 0 ≤ r) (hu : r ≤ 1) :
    lift (hold i A) r = ∫ s in (0:ℝ)..r i, lift A (update r i s) := by
  rw [Trail.lift_apply _ hr hu]
  rfl

theorem substitution (q : Radius I) (A : Weight I) (i : I) (hr : 0 ≤ r) (hu : r ≤ 1) :
    lift (hold i A) (square q r) = ∫ t in (0:ℝ)..r i,
      lift A (square q (update r i t)) * (2*q.val i*t) := by
  let F := fun s => lift A (update (square q r) i s)
  have hc : Continuous F := (lift A).continuous.comp (continuous_section _ _)
  have hd (t : ℝ) : HasDerivAt (fun t => q.val i*t^2) (2*q.val i*t) t := by
    convert (hasDerivAt_pow 2 t).const_mul (q.val i) using 1
    norm_num
    ring
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := r i)
    (f := fun t => q.val i*t^2) (f' := fun t => 2*q.val i*t)
    (fun t _ => hd t) (continuous_const.mul continuous_id).continuousOn hc
  have hs := square_mem q hr hu
  rw [hold_lift _ _ hs.1 hs.2,show square q r i = q.val i*(r i)^2 from rfl]
  simpa only [square_update,Function.comp_apply,zero_pow (by decide : 2 ≠ 0),
    mul_zero,F] using h.symm

variable [Fintype I] {F : (I → ℝ) → ℝ} {A : Weight I}

theorem density (i : I) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    r i * Predict.radius 2 (update r i t) = Predict.radius 2 r * t := by
  let C := ∏ x ∈ Finset.univ.erase i, Predict.radial 2 (r x)
  have h (s : ℝ) (hs : 0 ≤ s) : Predict.radius 2 (update r i s) = s*C := by
    rw [Predict.radius,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),update_self]
    have he : Predict.radial 2 s = s := by
      change |s| ^ (2-1:ℕ) = s
      rw [abs_of_nonneg hs,pow_one]
    rw [he]
    exact congrArg _ (Finset.prod_congr rfl fun x hx => by
      rw [update_of_ne (Finset.ne_of_mem_erase hx)])
  have he := h (r i) (hr i)
  rw [update_eq_self] at he
  rw [h t ht,he]
  ring

omit [DecidableEq I] in
def Reads (q : Radius I) (c : ℝ) (F : (I → ℝ) → ℝ) (A : Weight I) : Prop :=
  ∀ r : I → ℝ, 0 ≤ r → r ≤ 1 → c*F r = Predict.radius 2 r * lift A (square q r)

omit [DecidableEq I] in
theorem Reads.full (h : Reads q c F A) : c*F 1 = A q := by
  have he := h 1 zero_le_one le_rfl
  rw [Predict.radius_one,one_mul,square_one,
    Trail.lift_apply _ q.property.1 q.property.2] at he
  exact he

theorem Reads.sweep (h : Reads q c F A) (i : I) :
    Reads q (2*q.val i*c) (sweep i F) (hold i A) := by
  intro r hr hu
  rw [substitution q A i hr hu,FixedCenter.Large.Wick.sweep,← mul_assoc,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (show 0 ≤ r i from hr i)] at ht
  have he := h _ (update_nonneg hr i ht.1) ((update_le r i ht.2).trans hu)
  calc
    _ = 2*q.val i*r i * (c*F (update r i t)) := by ring
    _ = (r i * Predict.radius 2 (update r i t)) *
        (lift A (square q (update r i t)) * (2*q.val i)) := by rw [he];ring
    _ = _ := by rw [density i hr ht.1];ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Radial
