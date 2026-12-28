module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Gain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Connect

/-! A common pointwise lower bound for the response to an arbitrary
root, measured in units of its own row mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open Critical
open NonGaussian (betaChi)
open NonGaussian.Bridge (response response_comm response_nonneg)
open Current.Twist.Row.Jump (mean upper Good TwoLabel)
open Weak (level level_sq)
open Weak.Lower (portion)

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {β c ξ H m U : ℝ} {z : Site} {B L s t : ℕ} {D : Finset Site}

theorem lower_mean (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : α → I)
    {T : Finset α} (hm : 0 < m) (hU : 0 < U)
    (hp : Set.InjOn P T) (hq : ∀ x ∈ T, q (P x) = 1)
    (hl : ∀ x ∈ T, ∀ y ∈ T, m ≤ response G q (P x) (P y))
    (hu : ∀ x ∈ T, (∑ j ∈ T, response G q (P x) (P j)) ≤ U * T.card)
    (y : I) (x : α) (hx : x ∈ T) :
    m^2 / (16 * U^2) * mean G q P T y ≤ response G q y (P x) := by
  have hT : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x,hx⟩)
  have hy (j : α) (hj : j ∈ T) :
      (∑ i ∈ T, response G q (P i) (P j)) ≤ U * T.card :=
    (Finset.sum_congr rfl fun i _ => response_comm G q (P i) (P j)).trans_le (hu j hj)
  have h := Arrival.product_connect G hm (mul_pos hU hT) T P hp hq hl hy y (P x)
  rw [Arrival.product_eq,mul_div_cancel_right₀ _ hT.ne'] at h
  have hb : m ≤ (∑ i ∈ T, response G q (P x) (P i)) / T.card := by
    rw [le_div_iff₀ hT,mul_comm,← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum (hl x hx)
  have ha : 0 ≤ mean G q P T y :=
    div_nonneg (Finset.sum_nonneg fun _ _ => response_nonneg ..) hT.le
  apply le_of_mul_le_mul_left _ (show 0 < 16*U^2 by positivity)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb ha) hm.le).trans h)
  field_simp

def factor (c : ℝ) := (c/2)^2 / (16 * (72*slidingConstant)^2)

theorem factor_pos (hc : 0 < c) : 0 < factor c := by
  have hs := slidingConstant_pos
  unfold factor
  positivity

variable {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I}

theorem Ready.mean_lower (h : Ready G q P β B s t D)
    (hb : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hc : 0 < c)
    (hd : ∀ x ∈ D, x-z ∈ box (3*t))
    (hp : Set.InjOn P D) (hq : ∀ x ∈ D, q (P x) = 1)
    (hl : ∀ x ∈ D, ∀ y ∈ D, c/2 * level β t ^ 2 ≤ response G q (P x) (P y))
    (y : I) (x : Site) (hx : x ∈ D) :
    factor c * mean G q P D y ≤ response G q y (P x) := by
  have hs := slidingConstant_pos
  have hv := Weak.level_pos hb ht
  have hu (u : Site) (hm : u ∈ D) :
      (∑ j ∈ D, response G q (P u) (P j)) ≤ 72 * slidingConstant * level β t ^ 2 * D.card := by
    rw [level_sq hb]
    exact Current.Twist.Row.Jump.upper G q P hb ht h.size hd
      (fun i hi j hj => h.upper i (h.inside hi) j (h.inside hj)) u hm
  refine le_trans (le_of_eq ?_) (lower_mean G q P (by positivity) (by positivity) hp hq hl hu y x hx)
  unfold factor
  field_simp

theorem Ready.good_of_pair (h : Ready G q P β B s t D)
    (hb : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hc : 0 < c)
    (hd : ∀ x ∈ D, x-z ∈ box (3*t))
    (hp : Set.InjOn P D) (hq : ∀ x ∈ D, q (P x) = 1)
    (hl : ∀ x ∈ D, ∀ y ∈ D, c/2 * level β t ^ 2 ≤ response G q (P x) (P y))
    {y : I} (hw : TwoLabel G q P y D β ξ H z s L t) :
    Good G q P β (portion B) (factor c) ξ H z D s L t y :=
  ⟨h.bound,fun u hu => h.upper u (h.inside hu),h.mean_lower hb ht hc hd hp hq hl y,hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
end
