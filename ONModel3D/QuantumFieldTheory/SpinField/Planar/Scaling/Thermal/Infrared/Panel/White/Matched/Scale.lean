module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Matched
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! On one mass window the finite arm and the predictor use the same
temperature. Freeze the magnetic scale past the last calibrated box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Matched

open Critical MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi boxSum)
open Scaling.Equator
open Window.Prediction
open Dose (arm)

variable {β p A D : ℝ} {s t R : ℕ}

private theorem unit (hb : β ∈ Set.Ioc 0 betaChi) (s : ℕ) :
    1 ≤ boxSum (XY.freeState β) s :=
  one_le_susceptibility (free_regular hb).nonneg s

private theorem pos (hb : β ∈ Set.Ioc 0 betaChi) (s : ℕ) :
    0 < Window.Prediction.magnetic (XY.freeState β) s :=
  Real.sqrt_pos.mpr (div_pos (Length.positive hb s) (by positivity))

private theorem sq_magnetic (hb : β ∈ Set.Ioc 0 betaChi) (s : ℕ) :
    Window.Prediction.magnetic (XY.freeState β) s ^ 2 = boxSum (XY.freeState β) s / ((s:ℝ)+1)^3 :=
  Real.sq_sqrt (div_nonneg (Length.positive hb s).le (by positivity))

private theorem ratio_bound_raw (hβ : β ∈ Set.Ioc 0 betaChi)
    (hA : 0 < A) (hp : 0 ≤ p) (hb : ∀ r ≤ R, NonGaussian.Charge.Regular (boxSum (XY.freeState β)) p A r)
    (hst : s ≤ t) (ht : 1 ≤ t) (htR : t ≤ R) :
    boxSum (XY.freeState β) s ≤ A * (2:ℝ)^p * (((t:ℝ)+1)/(s+1))^(-p) * boxSum (XY.freeState β) t := by
  let r := max 1 s
  have hs : s ≤ r := le_max_right ..
  have hu : (r:ℝ) ≤ s+1 := by exact_mod_cast (show r ≤ s+1 by unfold r; omega)
  have ht' : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr ht
  have hv : 0 < (t:ℝ) := zero_lt_one.trans_le ht'
  have hx : (r:ℝ)/t ≤ 2 * (((t:ℝ)+1)/(s+1))⁻¹ := by
    rw [inv_div, ← mul_div_assoc, div_le_div_iff₀ hv (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (t:ℝ)+1),
      mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ (s:ℝ)+1)]
  have h := Real.rpow_le_rpow (by positivity) hx hp
  rw [Real.mul_rpow (by norm_num) (by positivity),Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity)] at h
  refine (Length.mono hβ hs).trans ((hb t htR r (le_max_left ..)
    (max_le ht hst)).trans ?_)
  rw [mul_assoc A ((2:ℝ)^p)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hA.le) (Length.positive hβ _).le

private theorem cutoff (hβ : β ∈ Set.Ioc 0 betaChi)
    (hA : 0 < A) (hp : 3/2 < p) (hp' : p ≤ 2)
    (hb : ∀ r ≤ R, NonGaussian.Charge.Regular (boxSum (XY.freeState β)) p A r) (hD : 1 ≤ D) :
    Profile (fun t => D * Window.Prediction.magnetic (XY.freeState β) (min t R)) (max 1 (A * (2:ℝ)^p)) ((3-p)/2) := by
  let C := max 1 (A * (2:ℝ)^p)
  have hc : 1 ≤ C := le_max_left ..
  have hc' := zero_lt_one.trans_le hc
  have hd := zero_lt_one.trans_le hD
  have hi : 1 ≤ Window.Prediction.magnetic (XY.freeState β) 0 := by
    refine le_of_sq_le_sq ?_ (pos hβ _).le
    simpa only [sq_magnetic hβ,Nat.cast_zero,zero_add,one_pow,div_one] using
      (unit hβ 0)
  refine ⟨hc,by linarith only [hp'],by linarith only [hp],
    by simpa only [min_eq_left (Nat.zero_le R)] using one_le_mul_of_one_le_of_one_le hD hi,fun t => mul_pos hd (pos hβ (min t R)),
    fun {s t} hst => ?_⟩
  let v := min t R
  have hv : v ≤ R := min_le_right ..
  have ht := pos hβ v
  have hr : 1 ≤ ((t:ℝ)+1)/(s+1) :=
    (one_le_div (by positivity)).mpr (add_le_add_left (Nat.cast_le.mpr hst) _)
  have hn : 1 ≤ C * (((t:ℝ)+1)/(s+1))^((3-p)/2) :=
    one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow hr (by linarith only [hp']))
  rcases le_or_gt v s with h|h
  · rw [show min s R = v by unfold v at h ⊢; omega]
    exact le_mul_of_one_le_left (mul_pos hd ht).le hn
  rw [min_eq_left (h.le.trans hv)]
  have he : (((v:ℝ)+1)/(s+1))^((3-p)/2) ≤ (((t:ℝ)+1)/(s+1))^((3-p)/2) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr (show v ≤ t from min_le_left ..)) _) (by positivity))
        (by linarith only [hp'])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he hc'.le) (mul_pos hd ht).le)
  have hu := ratio_bound_raw hβ hA (by linarith only [hp]) hb h.le (by omega) hv
  let r := ((v:ℝ)+1)/(s+1)
  have hr : 0 < r := by unfold r; positivity
  have hn' : A * (2:ℝ)^p ≤ C^2 := (le_max_right ..).trans (le_self_pow₀ hc (by decide))
  have hx : Window.Prediction.magnetic (XY.freeState β) s ^ 2 ≤ C^2 * r^(3-p) * Window.Prediction.magnetic (XY.freeState β) v ^ 2 := by
    rw [sq_magnetic hβ, sq_magnetic hβ]
    have hy := hu.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hn' (Real.rpow_nonneg hr.le (-p))) (Length.positive hβ v).le)
    refine (div_le_div_of_nonneg_right hy (by positivity : 0 ≤ ((s:ℝ)+1)^3)).trans_eq ?_
    rw [show (3:ℝ)-p = 3+ -p by ring,Real.rpow_add hr,Real.rpow_ofNat]
    unfold r
    field_simp
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow (C * _), mul_pow C, mul_pow D,
    ← Real.rpow_mul_natCast hr.le,show (3-p)/2 * ((2:ℕ):ℝ) = 3-p by push_cast; ring]
  exact (mul_le_mul_of_nonneg_left hx (sq_nonneg D)).trans_eq (by unfold r; ring)

private theorem shifted (hb : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) :
    Length.Weak.level β (t+1) ≤ Real.sqrt (8 * slidingConstant) * Window.Prediction.magnetic (XY.freeState β) t := by
  have hd := free_regular hb
  have hs := sliding_of_reflection hd.reflection hd.symmetric hd.nonneg ht (Nat.le_succ t)
  have hx := Length.positive hb t
  have ht' : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr ht
  have hu : ((t:ℝ)+1)^2 ≤ 8 * (t:ℝ)^2 := by
    nlinarith only [sq_nonneg ((t:ℝ)-1), ht', one_le_pow₀ ht' (n := 2)]
  have hc := slidingConstant_pos
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (pos hb t).le)
  rw [Length.Weak.level_sq hb, mul_pow, Real.sq_sqrt (by positivity), sq_magnetic hb]
  rw [Nat.cast_succ] at hs ⊢
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht0 : 0 < (t:ℝ) := zero_lt_one.trans_le ht'
  rw [div_le_iff₀ (by positivity)] at hs
  refine hs.trans ?_
  have hh := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ slidingConstant * (Length.X β t / (t:ℝ)^2) by
      exact mul_nonneg hc.le (div_nonneg hx.le (sq_nonneg _)))
  refine hh.trans_eq ?_
  change _ = 8 * slidingConstant * Length.X β t
  field_simp

private theorem arm_unit (β : ℝ) : arm β (box 0) 0 ≤ 1 := by
  unfold arm
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
  filter_upwards with σ
  exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_eq_of_mem_sphere,
    norm_eq_of_mem_sphere,one_mul])

theorem profile (ht : Current.BoundedTwist) (hp : 3/2 < p) (hp' : p ≤ 2) (hA : 0 < A) :
    ∃ D C : ℝ, 1 ≤ D ∧ 1 ≤ C ∧ ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ R : ℕ,
      (∀ r ≤ R, NonGaussian.Charge.Regular (boxSum (XY.freeState β)) p A r) →
      Profile (fun t => D * Window.Prediction.magnetic (XY.freeState β) (min t R)) C ((3-p)/2) ∧
      ∀ t ≤ R, arm β (box t) 0 ≤ D * Window.Prediction.magnetic (XY.freeState β) (min t R) := by
  obtain ⟨H,hH,h⟩ := Endpoint.arm_level ht
  let D := max 1 (H * Real.sqrt (8 * slidingConstant))
  have hD : 1 ≤ D := le_max_left ..
  refine ⟨D,max 1 (A * (2:ℝ)^p),hD,le_max_left ..,fun β hb R hr => ?_⟩
  have hβ := Length.in_band hb
  refine ⟨cutoff hβ hA hp hp' hr hD, fun t htR => ?_⟩
  rw [min_eq_left htR]
  rcases Nat.eq_zero_or_pos t with he|he
  · subst t
    refine (arm_unit β).trans (one_le_mul_of_one_le_of_one_le hD ?_)
    refine le_of_sq_le_sq ?_ (pos hβ _).le
    simpa only [sq_magnetic hβ,Nat.cast_zero,zero_add,one_pow,div_one] using unit hβ 0
  have hl := h β hβ (t+1) (by omega)
  rw [Nat.add_sub_cancel] at hl
  apply hl.trans
  refine (mul_le_mul_of_nonneg_left (shifted hβ he) (zero_le_one.trans hH)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (pos hβ t).le

open Scaling.Equator.Window.Bridge Scaling.Equator.Window.Bridge.High
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord)

theorem bound (ht : Current.BoundedTwist) (hp : 3/2 < p) (hp' : p ≤ 2) (hA : 0 < A) :
    ∃ D C : ℝ, 1 ≤ D ∧ 1 ≤ C ∧ ∀ (β : ℝ) (hβ : β ∈ Set.Icc (betaChi/2) betaChi), ∀ R : ℕ,
      (∀ r ≤ R, NonGaussian.Charge.Regular (boxSum (XY.freeState β)) p A r) →
      ∀ {Λ : Finset Site} {ι : Type} [Fintype ι] {x : ↥Λ} {E : ℝ}
        (Y : Channel ↥Λ ι) (L : Finset ↥Λ) (ξ : Pattern 2 Λ)
        (_hx : move x.val (box (R+1)) ⊆ Λ) (_hD : ∀ y ∈ L, y.val ∉ move x.val (box R))
        (_hA : ∀ k, 0 ≤ Y.amp k)
        (_hs : ∀ i, Y.price i ≤ E / boxSum (XY.freeState β) R) (i : Fin 2),
        moment (hidden (freeGraph (Length.in_band hβ).1.le Λ) L ξ).toMeasure (Y.input L ξ)
          (fun η => coord i x (splice L η ξ)) 16 ≤
            (4*C*C*shrink 16 C ((3-p)/2) (E*D^2) * (D*Window.Prediction.magnetic (XY.freeState β) R))^16 := by
  obtain ⟨D,C,hD,hC,hh⟩ := profile ht hp hp' hA
  refine ⟨D,C,hD,hC,fun β hβ R hr Λ ι _ x E Y L ξ hx hL hy hs i => ?_⟩
  obtain ⟨h,ha⟩ := hh β hβ R hr
  have hb := Length.in_band hβ
  have hd := zero_lt_one.trans_le hD
  let G t := D * Window.Prediction.magnetic (XY.freeState β) (min t R)
  have hg : G R = D * Window.Prediction.magnetic (XY.freeState β) R := by
    simp only [G,min_self]
  have hv : ((R:ℝ)+1)^3 * G R^2 = D^2 * boxSum (XY.freeState β) R := by
    rw [hg, mul_pow, sq_magnetic hb,mul_left_comm, mul_div_cancel₀ _ (by positivity)]
  have hs' (k) : Y.price k ≤ (E*D^2) / (((R:ℝ)+1)^3 * G R^2) := by
    rw [hv, mul_comm (D^2),mul_div_mul_right _ _ (pow_ne_zero 2 hd.ne')]
    exact hs k
  have hq := at_precision (by decide : 0 < 16) (show Even 16 from ⟨8,rfl⟩)
    ⟨hb.1.le,hb.2⟩ h ha Y L ξ hx hL hy hs' i
  simp only [min_self] at hq
  exact hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Matched
