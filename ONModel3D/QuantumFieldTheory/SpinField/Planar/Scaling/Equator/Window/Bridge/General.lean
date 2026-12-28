module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Discount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap
import Mathlib.Tactic.FieldSimp

/-! Retain the avoidance fraction in the integrable two-point
envelope, even at the same site and when either endpoint approaches
a face of the exact record. The exponent in the cutoff depends only
on the magnetic profile. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open StatisticalMechanics.PhaseDiagram.Decay.Radial (rad)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open NonGaussian (betaChi boxSum twoPoint)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response_le_twoPoint)
open NonGaussian.Bridge.Prediction (observedSites)
open Thermal.Dose (arm)
open Window.Prediction (Profile)
open Overlap (kernel proximity ordinaryCost singleCost pairCost)
open scoped ENNReal

namespace General

variable {Λ S : Finset Site} {r : ℕ} {c : Site} {C ν E H : ℝ}
    {G : ℕ → ℝ} {I : Type} [Fintype I] {μ : ProbabilityMeasure (SpinConfiguration 2)}
local notation "g" => freeGraph betaChi_pos.le Λ
local notation "T" => observedSites Λ S

theorem first (hμ : IsFreeBoundaryState betaChi μ) (A : Channel ↥Λ I)
    (i j : Fin 2) (a b : ↥Λ) :
    2 * A.moment g T i j a b 1 ≤ twoPoint μ (b.val-a.val) * miss μ S a.val b.val Λ := by
  rw [miss_at, Channel.fraction_mass _ _ _ _ (response_le_twoPoint hμ le_rfl a b)]
  exact A.first ..

theorem close (hμ : IsFreeBoundaryState betaChi μ) (A : Channel ↥Λ I)
    (i j : Fin 2) (a b : ↥Λ) :
    A.moment g T i j a b 2 ≤ miss μ S a.val b.val Λ := by
  refine le_trans ?_ ((first hμ A i j a b).trans
    (mul_le_of_le_one_left (miss_bounds hμ _ _ _ _).1
      ((le_abs_self _).trans (abs_spinTwoPoint_le_one μ _))))
  have hf : Bounded (fun p : (↥Λ → Spin 2) × (I → ℝ) => A.cov g T p.1 p.2 i j a b) :=
    ⟨(A.cov_cont g T i j a b).measurable,2,fun _ => A.cov_bound ..⟩
  rw [A.moment_joint,A.moment_joint]
  simp only [pow_one, ← integral_const_mul]
  refine integral_mono ((hf.abs.pow 2).integrable _) ((hf.abs.const_mul _).integrable _)
    (fun p => ?_)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (A.cov_bound ..) (abs_nonneg _)

/-- Use the box density at the smaller of the observation
radius and the actual separation. -/
theorem point (hμ : IsFreeBoundaryState betaChi μ) (h : Profile G C ν)
    (hg : ∀ t, boxSum μ t ≤ ((t:ℝ)+1)^3 * G t^2)
    (hr : 1 ≤ r) (x y : Site) (hd : 2 ≤ rad (x-y)) :
    twoPoint μ (y-x) ≤ ordinaryCost C * G r^2 * proximity r x y ^ (2*ν) := by
  let s := min r (rad (x-y))
  have hs : 1 ≤ s := le_min hr (by omega)
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hz : (s:ℝ) ≤ (↑(1:ℕ):ℝ) * ‖y - x‖ := by
    rw [Nat.cast_one,one_mul,← dist_eq_norm,dist_comm,← displacement]
    exact Nat.cast_le.mpr (min_le_right ..)
  have hi := NonGaussian.Threshold.twoPoint_le_density hμ (show 0 < s from hs)
    (by decide : 0 < 1) hz
  rw [Nat.cast_one,one_pow,mul_one] at hi
  have hv : NonGaussian.Threshold.boxDensity μ s ≤ 8 * (G s)^2 := by
    rw [NonGaussian.Threshold.boxDensity,div_le_iff₀ (by positivity)]
    have hm : ((s:ℝ)+1)^3 ≤ (2*s)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hs']) _
    exact (hg s).trans ((mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans_eq (by ring))
  have hu := pow_le_pow_left₀ (h.pos s).le (Overlap.profile_far (x := x) (y := y) h hr) 2
  refine hi.trans ((mul_le_mul_of_nonneg_left (hv.trans
      (mul_le_mul_of_nonneg_left hu (by norm_num))) Critical.pointDecayConstant_pos.le).trans_eq ?_)
  unfold ordinaryCost
  rw [mul_pow (8*C*G r),← Real.rpow_mul_natCast (Overlap.proximity_pos ..).le]
  push_cast
  rw [mul_comm ν]
  ring

private theorem interpolate {P L A B : ℝ} (hh : 1 ≤ H)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hl : 0 ≤ L) :
    (A * L / H + B / H^8) * (P*H)^2 ≤ (A+B) * P^2 * (H*L + 1/H) := by
  have hp' := zero_lt_one.trans_le hh
  have h₆ : 1 / H^6 ≤ 1 / H :=
    div_le_div_of_nonneg_left zero_le_one hp' (le_self_pow₀ hh (by decide : (6:ℕ) ≠ 0))
  calc
    _ = P^2 * (A * (H*L) + B * (1/H^6)) := by field_simp
    _ ≤ P^2 * (A * (H*L) + B * (1/H)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₆ hb)) (sq_nonneg _)
    _ ≤ P^2 * ((A+B) * (H*L) + (A+B) * (1/H)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (by positivity))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) (by positivity))) (sq_nonneg _)
    _ = _ := by ring

theorem weighted (hμ : IsFreeBoundaryState betaChi μ) (h : Profile G C ν)
    (ha : ∀ t, arm betaChi (box t) 0 ≤ G t)
    (hg : ∀ t, boxSum μ t ≤ ((t:ℝ)+1)^3 * G t^2)
    (A : Channel ↥Λ I) (hA : ∀ k, 0 ≤ A.amp k)
    (hE : 0 ≤ E) (he : ∀ x, A.price x ≤ E / (((r:ℝ)+1)^3 * G r^2))
    (hr : 1 ≤ r) (hv : move c (box (20*r)) ⊆ Λ)
    (i j : Fin 2) (a b : ↥Λ) (hi : a.val ∈ move c (box (7*r)))
    (hj : b.val ∈ move c (box (7*r))) (hh : 1 ≤ H) :
    A.moment g T i j a b 2 ≤ pairCost C ν E * (G r^2)^2 *
      ((H * miss μ S a.val b.val Λ + 1/H) * kernel ν r S a.val b.val) := by
  have hH := zero_lt_one.trans_le hh
  have hk := Overlap.kernel_nonneg ν r S a.val b.val
  have hl := (miss_bounds hμ S a.val b.val Λ).1
  have hc := Overlap.pairCost_pos h.one ν E
  have ho := Overlap.ordinaryCost_nonneg C
  by_cases hu : a ∈ T ∨ b ∈ T
  · simp only [Channel.moment,A.cov_zero _ _ _ _ i j hu,abs_zero,
      zero_pow (by decide : 2 ≠ 0),integral_zero]
    positivity
  have hx : a.val ∉ S := fun ha => hu (.inl ((NonGaussian.Bridge.Prediction.mem_observedSites ..).mpr ha))
  have hy : b.val ∉ S := fun hb => hu (.inr ((NonGaussian.Bridge.Prediction.mem_observedSites ..).mpr hb))
  let L := miss μ S a.val b.val Λ
  let R := 256 * singleCost C ν E ^ 2
  have hL : 0 ≤ L := hl
  have hR : 0 ≤ R := by unfold R; positivity
  rcases lt_or_ge (rad (a.val-b.val)) 2 with hd|hd
  · have hp : (8*C)^4 ≤ pairCost C ν E := by
      refine le_trans (b := 4*(8*C)^4) (le_mul_of_one_le_left (by positivity) (by norm_num)) ?_
      exact le_add_of_nonneg_right (add_nonneg ho hR)
    refine (close (S := S) hμ A i j a b).trans ?_
    have hm : L ≤ H*L + 1/H :=
      le_trans (le_mul_of_one_le_left hl hh) (le_add_of_nonneg_right (by positivity))
    calc
      L ≤ (H*L + 1/H) * ((8*C)^4 * (G r^2)^2 * kernel ν r S a.val b.val) :=
        hm.trans (le_mul_of_one_le_right (by positivity) (Overlap.close_kernel h hr hd S))
      _ = (8*C)^4 * (G r^2)^2 * ((H*L + 1/H) * kernel ν r S a.val b.val) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (sq_nonneg _))
        (by positivity)
  have hp := Overlap.proximity_pos r a.val b.val
  have h₁ : A.moment g T i j a b 1 ≤
      (ordinaryCost C * L / H) * (G r^2 * H) * proximity r a.val b.val ^ (2*ν) := by
    have ht := (first (S := S) hμ A i j a b).trans
      (mul_le_mul_of_nonneg_right (point hμ h hg hr a.val b.val hd) hl)
    refine le_trans (b := ordinaryCost C * G r^2 * proximity r a.val b.val ^ (2*ν) * L) ?_ ?_
    · have hn : 0 ≤ ordinaryCost C * G r^2 * proximity r a.val b.val ^ (2*ν) * L := by positivity
      change 2 * A.moment g T i j a b 1 ≤ _ * L at ht
      linarith only [ht,hn]
    exact le_of_eq (by field_simp)
  have h₈ : A.moment g T i j a b 8 ≤
      R / H^8 * (G r^2*H)^8 * Overlap.product r S a.val b.val ^ (8*ν) := by
    refine (Overlap.eighth h ha A hA hE he hr hv i j a b hi hj hd hx hy).trans_eq ?_
    unfold R
    field_simp
  have hG := h.pos r
  refine (Overlap.second A g T i j a b (by positivity : 0 < G r^2*H) h₁ h₈).trans ?_
  rw [← mul_assoc _ (H * miss μ S a.val b.val Λ + _) (kernel ν r S a.val b.val)]
  apply mul_le_mul_of_nonneg_right _ hk
  refine (interpolate (P := G r^2) hh ho hR hl).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity : 0 ≤ 4 * (8*C)^4)) (sq_nonneg _)) (by positivity)

theorem kernel_one (h : 1/2 ≤ ν) (r : ℕ) (S : Finset Site) (x y : Site) :
    1 ≤ kernel ν r S x y :=
  one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (Overlap.proximity_one ..) (by linarith only [h]))
    (Real.one_le_rpow (Overlap.product_one ..) (by linarith only [h]))

theorem cutoff {m : ℕ} {γ K P z L : ℝ} (hh : 1 ≤ H) (hg : 1 < γ)
    (hm : 1 ≤ (m:ℝ) * (γ-1)) (hp : 0 ≤ P) (hl : 0 ≤ L) (hk : 1 ≤ K)
    (hb : z ≤ P * K) (hw : z ≤ P * ((H*L + 1/H)*K)) :
    z ≤ P * (H^(m+1)*L + K^γ/H) := by
  have hH := zero_lt_one.trans_le hh
  rcases le_total K (H^m) with he|he
  · refine hw.trans (mul_le_mul_of_nonneg_left ?_ hp)
    rw [add_mul]
    refine add_le_add ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ H*L)).trans_eq ?_)
      (le_trans (b := K/H) ?_ (div_le_div_of_nonneg_right
        (Real.self_le_rpow_of_one_le hk hg.le) hH.le))
    · rw [pow_succ]
      ring
    exact le_of_eq (by ring)
  have ha : H ≤ K^(γ-1) := by
    refine (Real.self_le_rpow_of_one_le hh hm).trans ?_
    rw [Real.rpow_natCast_mul hH.le]
    exact Real.rpow_le_rpow (by positivity) he (sub_nonneg.mpr hg.le)
  refine hb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity)
    ((le_div_iff₀ hH).mpr ?_)) hp)
  refine (mul_le_mul_of_nonneg_left ha (zero_le_one.trans hk)).trans_eq ?_
  have hc := Real.rpow_add (zero_lt_one.trans_le hk) 1 (γ-1)
  rw [Real.rpow_one,show (1:ℝ)+(γ-1) = γ by ring] at hc
  exact hc.symm

theorem pair {m : ℕ} (hμ : IsFreeBoundaryState betaChi μ) (h : Profile G C ν)
    (ha : ∀ t, arm betaChi (box t) 0 ≤ G t)
    (hg : ∀ t, boxSum μ t ≤ ((t:ℝ)+1)^3 * G t^2)
    (A : Channel ↥Λ I) (hA : ∀ k, 0 ≤ A.amp k)
    (hE : 0 ≤ E) (he : ∀ x, A.price x ≤ E / (((r:ℝ)+1)^3 * G r^2))
    (hr : 1 ≤ r) (hv : move c (box (20*r)) ⊆ Λ)
    (i j : Fin 2) (a b : ↥Λ) (hi : a.val ∈ move c (box (7*r)))
    (hj : b.val ∈ move c (box (7*r))) (hh : 1 ≤ H)
    (hm : 1 ≤ (m:ℝ) * (Overlap.exponent ν-1)) :
    A.moment g T i j a b 2 ≤ pairCost C ν E * (G r^2)^2 *
      (H^(m+1) * miss μ S a.val b.val Λ + kernel ν r S a.val b.val ^ Overlap.exponent ν/H) :=
  cutoff hh (Overlap.exponent_gt h.lower h.upper) hm
    (mul_nonneg (Overlap.pairCost_pos h.one ν E).le (sq_nonneg _))
    (miss_bounds hμ _ _ _ _).1 (kernel_one h.lower ..)
    (Overlap.pair hμ h ha hg A hA hE he hr hv i j a b hi hj)
    (weighted hμ h ha hg A hA hE he hr hv i j a b hi hj hh)

end General

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
