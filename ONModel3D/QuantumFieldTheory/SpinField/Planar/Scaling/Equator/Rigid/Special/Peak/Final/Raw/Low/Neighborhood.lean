module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Trimmed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Supply all eight directional bounds and the spatial regularity
for the profile in the same scalar neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width_pos)
open scoped Topology

variable {s t u h R q r L ℓ C K ε a : ℝ} {x : Point 2} {m : ℕ}

open scoped ContDiff
open Source.Gate (safe safe_pos safe_eq)
namespace Model

variable {v z : Point 2} {A : ℝ}

structure Neighborhood (t u a ℓ A : ℝ) (x : Point 2) : Prop where
  time : t ∈ Icc (0:ℝ) 1
  motion : u ∈ Icc (0:ℝ) 1
  small : |a| ≤ 1/10000
  large : 10 ≤ ℓ
  side : A ∈ Icc (0:ℝ) 1
  position : ‖x‖ ≤ ℓ

namespace Neighborhood

variable {B : ℝ} (e : Neighborhood t u a ℓ A x)
include e

theorem positive : 0 < ℓ := lt_of_lt_of_le (by norm_num) e.large

theorem domain {v : Directions} (hv : ‖v‖ ≤ 1) {y : Point 2} (hy : ‖y‖ ≤ 4*ℓ) :
    good (base t u a ℓ x y + line A ℓ v) := by
  rw [location]
  have hp := e.positive
  have hh : ‖v.1‖ ≤ 1 ∧ ‖v.2‖ ≤ 1 := max_le_iff.mp hv
  refine ⟨e.time,e.motion,?_,?_,?_⟩
  · change |a+v.2/10000| ≤ _
    have hh := hh.2
    rw [Real.norm_eq_abs,abs_le] at hh
    rw [abs_le]
    constructor <;> linarith only [hh,abs_le.mp e.small]
  · change ‖ℓ⁻¹ • (x+A • v.1)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,Real.norm_of_nonneg e.side.1]
    linarith only [e.position,e.large,e.side.2,mul_le_of_le_one_right e.side.1 hh.1]
  change ‖ℓ⁻¹ • y‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp,mul_comm]
  exact hy

theorem estimate {v : Directions} (hv : ‖v‖ ≤ 1) {j : ℕ} (hj : j ≤ 8)
    (V : Fin j → Directions) (hV : ∀ i, ‖V i‖ ≤ 1) (hc : Budget value 8 4 C)
    {y : Point 2} (hy : ‖y‖ ≤ 4*ℓ) :
    let f := fun z => iteratedFDeriv ℝ j (fun w => family t u a ℓ A x w z) v V
    |f y| ≤ C ∧ ∀ z, ‖z‖ ≤ 4*ℓ → |f y-f z| ≤ C*(dist y z/ℓ) := by
  intro f
  have he (z) : f z = iteratedFDeriv ℝ j value (base t u a ℓ x z + line A ℓ v)
      (fun i => line A ℓ (V i)) := affine regular _ _ _ _
  have h := hc j hj _ (norm_bound (e.domain hv hy)) _
    (fun i => line_small e.side (le_trans (by norm_num) e.large) (hV i))
  refine ⟨(by rw [he]; exact h.1),?_⟩
  intro z hz
  have hh := h.2 _ (norm_bound (e.domain hv hz))
  rw [distance e.positive] at hh
  rw [he y,he z]
  exact hh

theorem short (hB : B ∈ Icc (1/2:ℝ) 10)
    (hc : Budget value 8 4 C) (hC : 1 ≤ C) (hl : C ≤ ℓ) :
    (∀ v, ‖v‖ ≤ 1 → Final.Moment.ShortShape B ℓ (family t u a ℓ A x v)) ∧
      Final.Moment.ShortDirections C B ℓ (family t u a ℓ A x) := by
  have hh : 0 < B := by linarith only [hB.1]
  have hp := zero_lt_one.trans_le hC
  have hm : B ≤ ℓ := hB.2.trans e.large
  constructor
  · intro v hv
    constructor
    · intro y hy
      have ha : |family t u a ℓ A x v y| ≤ 3 := value_bound (e.domain hv hy)
      have h₁ := log_le_sub_one_of_pos hh
      have h₂ := log_le_sub_one_of_pos (inv_pos.mpr hh)
      rw [log_inv] at h₂
      have h₃ : B⁻¹ ≤ 2 := by
        rw [← one_div,div_le_iff₀ hh]
        linarith only [hB.1]
      have h₄ : log B ≤ 4 := by
        rw [log_le_iff_le_exp hh]
        have hi := add_one_le_exp 2
        have ht := add_one_le_exp 1
        rw [show (4:ℝ) = 2+(1+1) by norm_num,exp_add,exp_add]
        exact hB.2.trans ((by norm_num : (10:ℝ) ≤ 3*(2*2)).trans
          (mul_le_mul (by linarith only [hi])
            (mul_le_mul (by linarith only [ht]) (by linarith only [ht]) zero_le_two
              (exp_pos _).le) (by norm_num) (exp_pos _).le))
      rw [abs_le] at ha ⊢
      constructor <;> linarith only [ha,h₂,h₃,h₄]
    intro y z hy hz he
    have h := (e.estimate hv (Nat.zero_le 8) Fin.elim0 (fun i => Fin.elim0 i) hc hy).2 z hz
    change |family t u a ℓ A x v y-family t u a ℓ A x v z| ≤ _ at h
    have ht := div_nonneg (dist_nonneg (x := y) (y := z)) hh.le
    have hr : C*(dist y z/ℓ) ≤ dist y z := by
      rw [← mul_div_assoc,div_le_iff₀ e.positive,mul_comm]
      exact mul_le_mul_of_nonneg_left hl dist_nonneg
    have hy' : dist y z ≤ 10*(dist y z/B) := by
      rw [← mul_div_assoc,le_div_iff₀ hh,mul_comm]
      exact mul_le_mul_of_nonneg_right hB.2 dist_nonneg
    linarith only [h,hr,hy',ht,self_le_rpow_of_le_one ht ((div_le_one hh).mpr he)
      (by norm_num : (1:ℝ)/8 ≤ 1)]
  intro v hv j _ hj V hV d
  exact ⟨fun y hy => (e.estimate hv hj V hV hc hy).1,fun y z hy hz =>
    ((e.estimate hv hj V hV hc hy).2 z hz).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left dist_nonneg hh hm) hp.le)⟩

end Neighborhood

end Model
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
