module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Weight

/-! The gate bounds the time at all sites outside the exceptional
set. One more holding interval can be charged at the exit step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay

open MeasureTheory
open Twist.Row.Jump (tile normal normal_pos)
open Twist.Row.Label (clock continuous_clock)
open Scaling.Thermal.Length.Weak.Stop (value)
open Scaling.Thermal.Length.Weak
open scoped ENNReal

variable {I : Type} {s t : ℕ} {Z A : Finset Site} {q r p : I → ℝ} (P : Site → I)

theorem clock_add (A : Finset Site) (q r p : I → ℝ) :
    clock q A P p = clock q A P r + clock r A P p := by
  simp only [clock,← Finset.sum_add_distrib,sub_add_sub_cancel]

theorem clock_le (A : Finset Site) (hq : q ≤ 1) (hr : 0 ≤ r) :
    clock q A P r ≤ A.card := by
  calc
    _ ≤ ∑ _i ∈ A, (1:ℝ) := Finset.sum_le_sum fun i _ =>
      (sub_le_self _ (hr (P i))).trans (hq (P i))
    _ = _ := by simp

theorem clock_step [DecidableEq I] (hi : Set.InjOn P (A : Set Site)) (hr : r ≤ 1)
    (y : I) {v : ℝ} (hv : 0 ≤ v) :
    clock r A P (Function.update r y v) ≤ 1 := by
  by_cases h : ∃ i ∈ A, P i = y
  · obtain ⟨i,hm,rfl⟩ := h
    rw [clock,Finset.sum_eq_single_of_mem i hm,Function.update_self]
    · exact (sub_le_self _ hv).trans (hr (P i))
    intro j hj hj'
    rw [Function.update_of_ne (fun he => hj' (hi hj hm he)),sub_self]
  have h' (i) (hi : i ∈ A) : P i ≠ y := fun he => h ⟨i,hi,he⟩
  rw [clock,Finset.sum_eq_zero (fun i hi => by rw [Function.update_of_ne (h' i hi),sub_self])]
  exact zero_le_one

theorem measured_add (D : Finset Site) (d : Site → ℝ) (q r p : I → ℝ) :
    measured D P d q p = measured D P d q r + measured D P d r p := by
  simp only [measured,← Finset.sum_add_distrib,← mul_add,sub_add_sub_cancel]

theorem measured_le (hs : 1 ≤ s) (t : ℕ) (Z D : Finset Site) (hr : r ≤ q) :
    measured D P (share s t Z) q r ≤ clock q D P r :=
  Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_left (sub_nonneg.mpr (hr (P i))) (share_le hs t Z i)

def allowance (q : I → ℝ) (P : Site → I) (s t : ℕ) (A : Finset Site) (r : I → ℝ) :=
  ENNReal.ofReal (normal s t * (Volume.unit t + 1 + clock q A P r))

theorem allowance_measurable [Fintype I] (q : I → ℝ) (s t : ℕ) (A : Finset Site) :
    Measurable (allowance q P s t A) :=
  (continuous_const.mul (continuous_const.add (continuous_clock q A P))).measurable.ennreal_ofReal

theorem allowance_le (hs : 1 ≤ s) (t : ℕ) (A : Finset Site) (hq : q ≤ 1) (hr : 0 ≤ r) :
    allowance q P s t A r ≤ ENNReal.ofReal (normal s t * (Volume.unit t + 1 + A.card)) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (clock_le P A hq hr)) (normal_pos hs t).le)

theorem value_le (hs : 1 ≤ s) (t : ℕ) (hz : Z ⊆ box (2*s)) (hq : q ≤ 1)
    (hr : 0 ≤ r) (he : r ≤ q) :
    value Z (Choose.weight s) (time q P t) r ≤
      ENNReal.ofReal (normal s t * (Weak.region s t).card) := by
  rw [value_eq q P hs hz (Finset.Subset.refl _) he]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((measured_le P hs t Z _ he).trans (clock_le P _ hq hr)) (normal_pos hs t).le)

theorem before (hs : 1 ≤ s) (hz : Z ⊆ box (2*s)) (ha : A ⊆ Weak.region s t)
    (hr : r ≤ q) (hc : clock q (Weak.region s t \ A) P r ≤ Volume.unit t + 1) :
    value Z (Choose.weight s) (time q P t) r ≤ allowance q P s t A r := by
  rw [value_eq q P hs hz (Finset.Subset.refl _) hr]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((measured_le P hs t Z _ hr).trans ?_) (normal_pos hs t).le)
  unfold clock
  rw [← Finset.sum_sdiff ha]
  exact add_le_add hc le_rfl

theorem before_add (hs : 1 ≤ s) (hD : 7*t ≤ s)
    (hz : Z ⊆ box (2*s)) (ha : A ⊆ Weak.region s t)
    (hr : r ≤ q) (hp : p ≤ r) (hc : clock q (Weak.region s t \ A) P r ≤ Volume.unit t + 1) :
    value Z (Choose.weight s) (time q P t) p ≤ allowance q P s t A p +
      ENNReal.ofReal (normal s t) *
        ENNReal.ofReal (measured (box (3*s)) P (share s t Z) r p) := by
  have hn := (normal_pos hs t).le
  have h₁ := before P hs hz ha hr hc
  have h₂ : allowance q P s t A r ≤ allowance q P s t A p :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Finset.sum_le_sum fun i _ => sub_le_sub le_rfl (hp (P i)))) hn)
  have hm := fun u => measured_nonneg (box (3*s)) P (d := share s t Z)
    (fun i _ => share_nonneg hs _ _ i) (p := q) (r := u)
  rw [value_eq q P hs hz (Weak.region_subset hD) (hp.trans hr),
    measured_add P _ _ q r p,mul_add,ENNReal.ofReal_add (mul_nonneg hn (hm r hr))
      (mul_nonneg hn (measured_nonneg _ _ (fun i _ => share_nonneg hs _ _ i) hp)),
    ← ENNReal.ofReal_mul hn,← value_eq q P hs hz (Weak.region_subset hD) hr]
  exact add_le_add (h₁.trans h₂) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay
end
