module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Clock.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Chain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Chain

/-! Induction through the finite historical interval. For the first
finitely many radii, the volume gives a common bound for the clock.
No scale beyond the current mass threshold is inspected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Clock

open Filter
open scoped Topology InnerProductSpace

open NonGaussian NonGaussian.Bridge
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Length.Arrival
open Newton.Contact (Roots)
open Current.Twist.Row
open Current.Twist.Row.Aperture.Time (clear_small step_out place_inside)
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Scaling.Record.Contact (clock)
open scoped ENNReal Classical

variable {β : Band} {N i j l L t R : ℕ} {a b : ↥(box N)} {z u : Site}
    {q : ↥(box N) → ℝ} {K C U k e c η F : ℝ}

local notation "ν" => XY.freeState β
local notation "G" => graph β N

open Current.Twist.Row.Aperture.Time (ratio ratio_pos diag_nonneg finite)

abbrev hit (b : Band) (N : ℕ) (q : ↥(box N) → ℝ) (z : Site) (t : ℕ) (x y : ↥(box N)) :=
  (Arrival.visit (graph b N) q x y (cube z t)).toReal

abbrev pay (b : Band) (N : ℕ) (q : ↥(box N) → ℝ) (z : Site) (t : ℕ) (x y : ↥(box N)) :=
  Label.diagonal (graph b N) q (box t) (place N z) x y

theorem pay_nonneg : 0 ≤ pay β N q z t a b := diag_nonneg ..

theorem pay_shift (h : ‖u‖ + t ≤ R) :
    pay β N q (z+u) t a b ≤ pay β N q z R a b := by
  refine Finset.sum_le_sum_of_injOn (fun v => u+v)
    (fun _ _ _ _ he => add_left_cancel he) ?_ (fun v _ => ?_) (fun _ _ _ => four_nonneg ..)
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact mem_box_norm.mpr ((norm_add_le _ _).trans
      ((add_le_add le_rfl (mem_box_norm.mp hv)).trans h))
  · simp only [place,add_assoc,le_refl]

theorem pay_mono (h : t ≤ R) : pay β N q z t a b ≤ pay β N q z R a b :=
  Finset.sum_le_sum_of_subset_of_nonneg (box_subset h) (fun _ _ _ => four_nonneg ..)

theorem clock_pos (β : Band) (i : ℕ) : 0 < clock (XY.freeState β) i :=
  mul_pos (by positivity) (Ratio.amplitude_pos (in_band β.property).1 _)

theorem clock_ratio (β : Band) (hij : i ≤ j) (ht : 2^j ≤ t*2^i) :
    clock (XY.freeState β) j ≤ (t:ℝ)^3 * clock (XY.freeState β) i := by
  have hu : (2:ℝ)^j ≤ t * (2:ℝ)^i := by exact_mod_cast ht
  have ha := Ratio.amplitude_antitone (in_band β.property).1.le
    (show (2:ℕ)^i ≤ 2^j from Nat.pow_le_pow_right (by decide) hij)
  unfold clock
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hu 3) ha
    (Ratio.amplitude_pos (in_band β.property).1 _).le (by positivity)).trans_eq (by ring)

def Budget (β : Band) (N i : ℕ) (K : ℝ) : Prop :=
  ∀ q z, Linear.Clear (N := N) q z (10 * 2^i) → ∀ a b,
    ¬cube z (10*2^i) a → ¬cube z (10*2^i) b →
      hit β N q z (2^i) a b * clock (XY.freeState β) i ≤ K * pay β N q z (10*2^i) a b

theorem budget_small (hK : clock (XY.freeState β) i ≤ K) : Budget β N i K := by
  intro q z hq a b _ _
  have ht : (2:ℕ)^i ≤ 10*2^i := by omega
  have hh : hit β N q z (2^i) a b ≤ pay β N q z (2^i) a b := by
    refine finite _ hq.nonneg (fun x hx => hq.intact _ (place_inside hq ht x hx)) ?_
    intro x hx
    refine ⟨x.val-z,hx,Subtype.ext ?_⟩
    rw [place_eq hq.room _ (box_subset ht hx)]
    abel
  rw [mul_comm K]
  exact mul_le_mul (hh.trans (pay_mono ht)) hK (clock_pos β i).le pay_nonneg

theorem step (hl : L ≤ 2^l) (hij : j = i+l)
    (ht : Square β N L i C) (hC : 0 ≤ C) (hb : Budget β N j K)
    (hK : 0 ≤ K) (hu : (((ratio l:ℕ):ℝ)^3)^4 * C ≤ K) :
    Budget β N (j+1) K := by
  intro q z hq a b ha hB
  let M := ((ratio l):ℝ)^3
  have hm : 0 < M := pow_pos (Nat.cast_pos.mpr (ratio_pos l)) _
  have hr : L*2^i ≤ 2^j :=
    (Nat.mul_le_mul_right _ hl).trans_eq (by rw [hij,pow_add,mul_comm])
  have hi : (2:ℕ)^i ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
  have he : (2:ℕ)^(j+1) = 2*2^j := by rw [pow_succ,mul_comm]
  have hr' : 2 * 2^(j+1) = ratio l * 2^i := by
    rw [he,hij,pow_add,ratio]
    ring
  have h₀ : 0 ≤ pay β N q z (10*2^(j+1)) a b := pay_nonneg
  have h₁ : 0 ≤ K * pay β N q z (10*2^(j+1)) a b := mul_nonneg hK h₀
  apply le_of_mul_le_mul_left _ hm
  rw [mul_left_comm M]
  refine Linear.sum_bound G (A := cube z (2^(j+1))) (r := 2^i)
    (S := box (2^(j+1)+2^i)) (z := z) (B := ratio l)
    (ratio_pos l) (by omega : 2^(j+1)+2^i ≤ ratio l * 2^i) (Finset.Subset.refl _)
    (mul_pos hm (clock_pos β (j+1))).le h₁ hq.nonneg
    (fun _ _ h => Linear.target_cover (2^i) h) ?_
  intro u hv
  have hs : ‖u‖ + ↑(10*2^j:ℕ) ≤ (↑(10*2^(j+1):ℕ):ℝ) := by
    refine (add_le_add (mem_box_norm.mp hv) le_rfl).trans ?_
    exact_mod_cast (show 2^(j+1)+2^i+10*2^j ≤ 10*2^(j+1) by omega)
  have hx : ¬cube (z+u) (10*2^j) a := fun h => ha (Linear.cube_shift hs h)
  have hy : ¬cube (z+u) (10*2^j) b := fun h => hB (Linear.cube_shift hs h)
  have hz := hq.shift hs
  have hc : L*2^i ≤ 10*2^j := by omega
  have hh := ht q (z+u) (clear_small hz hc) a b (fun h => hx (box_subset hc h))
    (fun h => hy (box_subset hc h))
  have hd := (hb q (z+u) hz a b hx hy).trans
    (mul_le_mul_of_nonneg_left (pay_shift hs) hK)
  have hd' : hit β N q (z+u) (L*2^i) a b * clock (XY.freeState β) j ≤
      K * pay β N q z (10*2^(j+1)) a b :=
    (mul_le_mul_of_nonneg_right
      (ENNReal.toReal_mono (visit_finite G hq.nonneg)
        (visit_mono G (fun _ h => box_subset hr h))) (clock_pos β j).le).trans hd
  have hpay : pay β N q (z+u) (3*2^i) a b ≤ pay β N q z (10*2^(j+1)) a b :=
    (pay_mono (by omega : 3*2^i ≤ 10*2^j)).trans (pay_shift hs)
  exact Current.Twist.Row.Aperture.Time.absorb ENNReal.toReal_nonneg (clock_pos β _).le (clock_pos β i).le (clock_pos β j).le
    h₀ hm.le hK (clock_ratio β (by omega : i ≤ j+1) (by omega))
    (clock_ratio β (Nat.le_succ j) (le_trans (by omega : 2^(j+1) ≤ ratio l * 2^i)
      (Nat.mul_le_mul_left _ hi)))
    (hh.trans (mul_le_mul_of_nonneg_left hpay (mul_nonneg hC ENNReal.toReal_nonneg)))
    hd' hu


theorem chain (hC : 0 < C)
    (hs : ∀ᶠ i : ℕ in atTop, ∀ b : Band, (2:ℝ)^i * m b ≤ 1 →
      ∀ᶠ N in atTop, Square b N L i C) :
    ∃ K > (0:ℝ), ∀ b : Band, ∀ i : ℕ, (2:ℝ)^i * m b ≤ 1 →
      ∀ᶠ N in atTop, Budget b N i K := by
  obtain ⟨d,hd⟩ := eventually_atTop.mp hs
  let V := ((2:ℝ)^(d+L))^3
  let U := (((ratio L:ℕ):ℝ)^3)^4 * C
  let K := max U V
  have hK : 0 < K := lt_of_lt_of_le (by unfold V; positivity) (le_max_right ..)
  refine ⟨K,hK,fun β n => ?_⟩
  have hβ := in_band β.property
  have hsmall (j : ℕ) (hj : j ≤ d+L) (N : ℕ) : Budget β N j K := by
    apply budget_small
    refine le_trans ?_ (le_max_right ..)
    exact (mul_le_of_le_one_right (by positivity) (Ratio.amplitude_le_one hβ.1.le _)).trans
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two hj) _)
  induction n with
  | zero => exact fun _ => Eventually.of_forall (hsmall 0 (by omega))
  | succ j ih =>
    intro h
    by_cases hj : j+1 ≤ d+L
    · exact Eventually.of_forall (hsmall _ hj)
    have hw := dyadic_mono hβ (Nat.le_succ j) h
    filter_upwards [ih hw,hd (j-L) (by omega) β (dyadic_mono hβ (Nat.sub_le ..) hw)]
      with N hn he
    exact step L.lt_two_pow_self.le (by omega) he hC.le hn hK.le (le_max_left ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Clock
end
