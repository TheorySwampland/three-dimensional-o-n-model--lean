module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen.Power

/-! A failed peak test forces a superlinear susceptibility
history at the very same temperature. The whole window of
scales uses a common exponent, independent of the failed price. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

open Critical
open NonGaussian.Budget (Segment)
open Current.Twist.Row.Surface (Layout Run)
open Current.Twist.Row.Displace (discount)
open scoped ENNReal

local notation "step" => Current.Twist.Row.Surface.Short.small

variable {i j l : ℕ} {β : Band} {J : List Segment} (a : Settings l)

theorem Settings.positive : 0 < a.k := by
  have hk := a.width
  omega

theorem Settings.low : (l+2+3) * 2^j ≤ 2^(j+a.r) := by
  rw [pow_add,mul_comm (2^j)]
  exact Nat.mul_le_mul_right _ a.fit

theorem Settings.high (hi : a.r ≤ i) : (a.H+5) * 2^(i-a.r) ≤ 2^i := by
  exact (Nat.mul_le_mul_right _ a.rim).trans_eq
    (by rw [← pow_add,Nat.add_sub_of_le hi])

theorem Settings.layout (hij : j+a.r+a.r ≤ i)
    (hJ : Sequence β a.w a.m a.k (j+a.r) (i-a.r) J) :
    Layout (step a.M) a.M a.k (i-a.r) (2^i) (2^j) J := by
  have hh := Current.Twist.Row.Surface.Short.positive a.slow.plenty
  have hr : 2 ≤ a.r := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((by decide : 2^2 ≤ 1000).trans a.outside)
  refine Layout.dyadic (Run.of_admissible hJ.admissible a.positive a.positive)
    a.positive (div_nonneg hh.le (by norm_num)) (Current.Twist.Row.Surface.Short.bound a.slow.plenty)
    a.outside a.tiny ?_ (by omega) ?_
  · rw [Nat.sub_add_cancel (by omega : a.r ≤ i)]
  · exact fun e he => (Nat.add_le_add_left hr _).trans (hJ.bottom e he)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {N : ℕ} {G : NonGaussian.Bridge.Graph I E} {S : Finset I}
    {π : ↥(box N) → I} {K : ℝ}

theorem Settings.estimate (hl : 4 ≤ l) (hij : j+a.r+a.r ≤ i) (hi : Weak.Peak β i)
    (hg : Available G π S β l (2^i)) :
    Estimate G π S β K (allowance a.M a.k a.r) (exponent a.M a.k) l (2^i) (2^j) := by
  obtain ⟨J,hJ,_,hcount⟩ := schedule hi a.positive a.many hij
  have hlayout := a.layout hij hJ
  have hl₀ : 6 * 2^j ≤ 2^i :=
    ((Nat.mul_le_mul_right _ (by omega : 6 ≤ l+2+3)).trans a.low).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hh := Nat.mul_le_mul_right (2^i) hl
  intro w p hp q hq hq' hc x hx h hh' v hv hv' f hf hf' W Q P Y hcap hbad
  obtain ⟨hctx,hfull⟩ := hg w p hp q hq hq' hc
  have hy := positive_sum (β := β) (by omega : 1 ≤ l)
    hp hq hq' hc hx hv hv' hf hf' hcap hbad
  have hj := (hp.restrict (by omega : 2*2^i ≤ l*2^i)).jump
  obtain ⟨u,hu,hc'⟩ := charge (S := S) (hh := hh') hl a.radius (le_refl 7)
    (one_le_pow₀ one_le_two) hl₀ (by omega : 1 ≤ l+2) a.low hJ.bottom
    (a.high (by omega)) hJ.admissible a.slow.plenty a.width hJ.short hlayout a.trial
    hJ.window hctx hfull hx hj hv.le hy
  have hv₀ := mul_pos (by norm_num : (0:ℝ)<64) (Current.Twist.Row.Surface.factor_pos (step a.M) a.M J)
  refine ⟨_,hv₀,u,hu,hc'.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ hv₀).mpr ?_) hy.le))⟩
  rw [mul_right_comm (2*6:ℝ)]
  push_cast
  exact a.slow.budget hJ hcount (step a.M)

theorem Settings.peak_family {H : ℕ} (h : Cover H) (hH : 1 ≤ H) (hl : H+3 ≤ l)
    (hij : j+a.r+a.r ≤ i) (hi : Weak.Peak β i) :
    Family (in_band β.property).1.le K (allowance a.M a.k a.r)
      (exponent a.M a.k) N l (2^i) (2^j) :=
  family h hH hl hi (fun hg => a.estimate (by omega) hij hi hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open Critical Filter
open NonGaussian.Charge (Regular)

theorem regular {H l : ℕ} {C : ℝ} (h : Cover H) (hH : 1 ≤ H) (hl : H+3 ≤ l) (hC : 0 ≤ C) :
    ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧ ∀ β : Band, ∀ i K, 0 ≤ K → Violation β K C l i →
      Regular (X β) (1+δ) A (2^i) := by
  obtain ⟨a⟩ := Screen.settings l
  let D := max (l+2) (max (Nat.ceil slidingConstant) (2^(a.r+a.r)))
  have hd : l+2 ≤ D := le_max_left ..
  have hs : slidingConstant ≤ (D:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left ..).trans (le_max_right ..)))
  have hc : 2^(a.r+a.r) ≤ D := (le_max_right ..).trans (le_max_right ..)
  have hh := a.slow.positive a.k
  obtain ⟨A,hA,hist⟩ := history (by omega : 4 ≤ l) hC hh
    (Screen.allowance_pos a.M a.k a.r).le hd hs (le_refl (0:ℝ))
    (fun _ i _ _ hi j _ hj => Eventually.of_forall fun _ => a.peak_family h hH hl
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by
        rw [Nat.add_assoc,pow_add,mul_comm]
        exact (Nat.mul_le_mul_right _ hc).trans hj)) hi.peak)
  exact ⟨_,A,hh,hA,hist⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
