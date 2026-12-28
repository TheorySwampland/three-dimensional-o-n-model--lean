module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Row

/-! If the mass of exceptional marks in each small cube is at most
a short clock times the mass of bridges visiting it, a fixed dyadic
grid controls the whole exceptional mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover

open Filter NonGaussian Qualification
open NonGaussian.Bridge (freeGraph ordinary)
open NonGaussian.Threshold (betaChi_pos)
open IntegerCharge.Growth.History (State)
open Scaling.Record.Contact (Annulus region grid grid_card clock clock_pos unit TimeBound)
open Scaling.Thermal.Length (ends)
open Saving (Cell)
open scoped ENNReal Classical

variable {ν : State} {p A K C : ℝ} {B N i j : ℕ}

private theorem normalized (hν : IsFreeBoundaryState betaChi ν)
    (hij : i ≤ j) (hC : 0 < C) {Z : ℝ≥0∞}
    (h : Z * ENNReal.ofReal (amplitude ν (2^i)) ≤ ENNReal.ofReal (C * amplitude ν (2^j))) :
    Z ≤ ENNReal.ofReal C := by
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr
    (amplitude_pos hν (2^i))).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hC.le]
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (amplitude_antitone hν (Nat.pow_le_pow_right (by decide) hij)) hC.le))

private theorem full (V : Annulus) (hij : i ≤ j)
    (h : (2:ℝ)^i ≤ V.a/4 * 2^j)
    (hu : ∀ z : Site, ENNReal.ofReal (unit ν j) *
      (∑ e ∈ ends (V.a/4) (V.A+V.a) j z, hit N i z e) ≤ ENNReal.ofReal C)
    (E : Cell N → Cell N × Cell N → ℝ≥0∞) (m : ℝ≥0∞)
    (he : ∀ (z : Site) (U : Cell N × Cell N), (∑ x ∈ Finset.univ.filter
      (fun x : Cell N => x.val-z ∈ box (2^i)), E x U) ≤
      m * ∑' w : List (Cell N), if ∃ a ∈ w, a.val-z ∈ box (2^i)
        then ordinary (freeGraph betaChi_pos.le (box N)) 1 U.1 U.2 w else 0) :
    (∑ x ∈ Finset.univ.filter (fun x : Cell N => x.val ∈ region V j),
      ENNReal.ofReal (unit ν j) * ∑ U ∈ Saving.ends V N j x.val, E x U) ≤
      (grid (V.C+2) i j).card • (m * ENNReal.ofReal C) := by
  refine (grid_sum V hij _).trans (Finset.sum_le_card_nsmul _ _ _ fun z _ => ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_right (cube_sum V h E m (he z)) _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (hu z) m

theorem short (hν : IsFreeBoundaryState betaChi ν)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hB : 10 ≤ B) (hK : 0 < K) (hh : TimeBound ν B K) (V : Annulus) :
    ∀ᶠ d : ℕ in atTop, ∃ D : ℝ, 0 < D ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ (E : Cell N → Cell N × Cell N → ℝ≥0∞) (τ : ℝ), 0 < τ →
      (∀ (z : Site) (U : Cell N × Cell N), (∑ x ∈ Finset.univ.filter
        (fun x : Cell N => x.val-z ∈ box (2^(j-d))), E x U) ≤
        ENNReal.ofReal (τ * clock ν j) * ∑' w : List (Cell N),
          if ∃ a ∈ w, a.val-z ∈ box (2^(j-d))
            then ordinary (freeGraph betaChi_pos.le (box N)) 1 U.1 U.2 w else 0) →
      (∑ x ∈ Finset.univ.filter (fun x : Cell N => x.val ∈ region V j),
        ENNReal.ofReal (unit ν j) * ∑ U ∈ Saving.ends V N j x.val, E x U) ≤
          ENNReal.ofReal (D * τ * clock ν j) := by
  have ha := pos_of_mul_pos_left (zero_lt_one.trans_le V.room) (by positivity)
  obtain ⟨F,hF,L,hu⟩ := hit_bound hν hp hA hg hB hK hh (V.a/4) (V.A+V.a) (by positivity)
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (V.L+2)] with d hd hd'
  let G := (3 * (↑(V.C+2:ℕ)+1:ℝ))^3 * ((2:ℝ)^d)^3
  refine ⟨G*F,by unfold G; positivity,?_⟩
  filter_upwards [eventually_ge_atTop d] with j hj
  have hij := Nat.sub_le j d
  have hs : (2:ℝ)^(j-d) ≤ V.a/4 * 2^j := by
    have ht : 1 ≤ V.a/4 * 2^d := by
      have hl := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hd')
        (show 0 ≤ V.a/4 by positivity)
      rw [pow_add] at hl
      linarith only [hl,V.room]
    refine (le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℝ)^(j-d)) ht).trans_eq ?_
    rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hj]
  have hcount : ((grid (V.C+2) (j-d) j).card : ℝ) ≤ G := by
    have he : (2:ℝ)^j / 2^(j-d) = 2^d := by
      rw [div_eq_mul_inv,← pow_sub₀ (2:ℝ) two_ne_zero hij,show j-(j-d) = d by omega]
    exact (grid_card (V.C+2) hij).trans_eq (by rw [he])
  filter_upwards [hu (j-d) j (by omega)] with N hn E τ hτ he
  refine (full V hij hs (fun z => normalized hν hij hF (hn z)) E _ he).trans ?_
  have ht := clock_pos hν j
  rw [nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hcount
    (by positivity : 0 ≤ τ * clock ν j * F)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover
