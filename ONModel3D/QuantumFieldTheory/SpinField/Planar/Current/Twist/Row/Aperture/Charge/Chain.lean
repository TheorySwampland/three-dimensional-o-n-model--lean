module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Cover

/-! Absorb the larger hit by induction. The observation window is
covered by smaller windows at one fixed ratio. After squaring, the
larger hit from the entrance estimate fits in a half-size window,
and both time sums fit in the same tenfold box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Time

open NonGaussian NonGaussian.Bridge
open Scaling.Thermal.Length
open Scaling.Thermal.Length.Arrival
open scoped ENNReal Classical
open Filter
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open StatisticalMechanics.PhaseDiagram
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Scaling.Thermal
open Scaling.Record.Contact (clock)
open Qualification (amplitude)
open Newton.Contact (Roots)

local notation "ν₀" => XY.freeState betaChi

variable {N i j l L t R : ℕ} {a b : ↥(box N)} {z u : Site} {q : ↥(box N) → ℝ}
  {K C : ℝ}

theorem pay_nonneg : 0 ≤ pay N q z t a b := diag_nonneg ..

theorem pay_shift (h : ‖u‖ + t ≤ R) :
    pay N q (z+u) t a b ≤ pay N q z R a b := by
  refine Finset.sum_le_sum_of_injOn (fun v => u+v)
    (fun _ _ _ _ he => add_left_cancel he) ?_ (fun v _ => ?_) (fun _ _ _ => four_nonneg ..)
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact mem_box_norm.mpr ((norm_add_le _ _).trans
      ((add_le_add le_rfl (mem_box_norm.mp hv)).trans h))
  · simp only [place,add_assoc,le_refl]

theorem pay_mono (h : t ≤ R) : pay N q z t a b ≤ pay N q z R a b :=
  Finset.sum_le_sum_of_subset_of_nonneg (box_subset h) (fun _ _ _ => four_nonneg ..)

theorem clock_pos (i : ℕ) : 0 < clock ν₀ i :=
  mul_pos (by positivity) (Qualification.amplitude_pos free_at_chi _)

theorem clock_ratio (hij : i ≤ j) (ht : 2^j ≤ t*2^i) :
    clock ν₀ j ≤ (t:ℝ)^3 * clock ν₀ i := by
  have hu : (2:ℝ)^j ≤ t * (2:ℝ)^i := by exact_mod_cast ht
  have ha := Qualification.amplitude_antitone free_at_chi
    (show (2:ℕ)^i ≤ 2^j from Nat.pow_le_pow_right (by decide) hij)
  unfold clock
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hu 3) ha
    (Qualification.amplitude_pos free_at_chi _).le (by positivity)).trans_eq (by ring)

def Budget (N i : ℕ) (K : ℝ) : Prop :=
  ∀ q z, Linear.Clear (N := N) q z (10 * 2^i) → ∀ a b,
    ¬cube z (10*2^i) a → ¬cube z (10*2^i) b →
      hit N q z (2^i) a b * clock ν₀ i ≤ K * pay N q z (10*2^i) a b

theorem budget_small (hK : clock ν₀ i ≤ K) : Budget N i K := by
  intro q z hq a b _ _
  have ht : (2:ℕ)^i ≤ 10*2^i := by omega
  have hh : hit N q z (2^i) a b ≤ pay N q z (2^i) a b := by
    refine finite _ hq.nonneg (fun x hx => hq.intact _ (place_inside hq ht x hx)) ?_
    intro x hx
    refine ⟨x.val-z,hx,Subtype.ext ?_⟩
    rw [place_eq hq.room _ (box_subset ht hx)]
    abel
  rw [mul_comm K]
  exact mul_le_mul (hh.trans (pay_mono ht)) hK (clock_pos i).le pay_nonneg

private theorem absorb {x y c d e H M : ℝ}
    (hy : 0 ≤ y) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hcd : c ≤ M*d) (hce : c ≤ M*e)
    (hs : x^2*d ≤ C*y*H) (hb : y*e ≤ K*H) (hu : M^4*C ≤ K) :
    x * (M*c) ≤ K*H := by
  have hv := mul_le_mul hcd hce hc (mul_nonneg hM hd)
  apply le_of_sq_le_sq _ (mul_nonneg hK hH)
  calc
    _ = M^2 * x^2 * (c*c) := by ring
    _ ≤ M^2 * x^2 * (M*d * (M*e)) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = M^4 * (x^2*d) * e := by ring
    _ ≤ M^4 * (C*y*H) * e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) he
    _ = M^4*C*(y*e)*H := by ring
    _ ≤ K*(K*H)*H := mul_le_mul_of_nonneg_right (mul_le_mul hu hb (by positivity) hK) hH
    _ = _ := by ring

def ratio (l : ℕ) := 4 * 2^l

theorem ratio_pos (l : ℕ) : 0 < ratio l := by unfold ratio; positivity

theorem step (hl : L ≤ 2^l) (hij : j = i+l)
    (ht : Square N L i C) (hC : 0 ≤ C) (hb : Budget N j K)
    (hK : 0 ≤ K) (hu : (((ratio l:ℕ):ℝ)^3)^4 * C ≤ K) :
    Budget N (j+1) K := by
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
  have h₀ : 0 ≤ pay N q z (10*2^(j+1)) a b := pay_nonneg
  have h₁ : 0 ≤ K * pay N q z (10*2^(j+1)) a b := mul_nonneg hK h₀
  apply le_of_mul_le_mul_left _ hm
  rw [mul_left_comm M]
  refine Linear.sum_bound (graph N) (A := cube z (2^(j+1))) (r := 2^i)
    (S := box (2^(j+1)+2^i)) (z := z) (B := ratio l)
    (ratio_pos l) (by omega : 2^(j+1)+2^i ≤ ratio l * 2^i) (Finset.Subset.refl _)
    (mul_pos hm (clock_pos (j+1))).le h₁ hq.nonneg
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
  have hd' : hit N q (z+u) (L*2^i) a b * clock ν₀ j ≤
      K * pay N q z (10*2^(j+1)) a b :=
    (mul_le_mul_of_nonneg_right
      (ENNReal.toReal_mono (visit_finite (graph N) hq.nonneg)
        (visit_mono (graph N) (fun _ h => box_subset hr h))) (clock_pos j).le).trans hd
  have hpay : pay N q (z+u) (3*2^i) a b ≤ pay N q z (10*2^(j+1)) a b :=
    (pay_mono (by omega : 3*2^i ≤ 10*2^j)).trans (pay_shift hs)
  exact absorb ENNReal.toReal_nonneg (clock_pos _).le (clock_pos i).le (clock_pos j).le
    h₀ hm.le hK (clock_ratio (by omega : i ≤ j+1) (by omega))
    (clock_ratio (Nat.le_succ j) (le_trans (by omega : 2^(j+1) ≤ ratio l * 2^i)
      (Nat.mul_le_mul_left _ hi)))
    (hh.trans (mul_le_mul_of_nonneg_left hpay (mul_nonneg hC ENNReal.toReal_nonneg)))
    hd' hu

theorem chain (hC : 0 < C)
    (hs : ∀ᶠ i : ℕ in atTop, ∀ᶠ N in atTop, Square N L i C) :
    ∃ K > (0:ℝ), ∀ i : ℕ, ∀ᶠ N in atTop, Budget N i K := by
  obtain ⟨d,hd⟩ := eventually_atTop.mp hs
  let V := ∑ i ∈ Finset.range (d+L+1), clock ν₀ i
  let U := (((ratio L:ℕ):ℝ)^3)^4 * C
  let K := max U V
  have hp := ratio_pos L
  have hK : 0 < K := lt_of_lt_of_le (by unfold U; positivity) (le_max_left ..)
  have hsmall (j : ℕ) (hj : j ≤ d+L) (N : ℕ) : Budget N j K :=
    budget_small ((Finset.single_le_sum (f := clock ν₀) (fun n _ => (clock_pos n).le)
      (Finset.mem_range.mpr (by omega : j < d+L+1))).trans (le_max_right ..))
  refine ⟨K,hK,fun n => ?_⟩
  induction n with
  | zero => exact Eventually.of_forall (hsmall 0 (by omega))
  | succ j ih =>
    by_cases hj : j+1 ≤ d+L
    · exact Eventually.of_forall (hsmall _ hj)
    filter_upwards [ih,hd (j-L) (by omega)] with N hn he
    exact step L.lt_two_pow_self.le (by omega) he hC.le hn hK.le (le_max_left ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Time
end
