module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Board
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Spread

/-!
# A row estimate uniform over the magnetic input laws

Only the susceptibility history at the working board radius enters the proof.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Planar.Recovery (location)
open Planar.Recovery.Smooth (board distance board_card mesh_grows)
open StatisticalMechanics.PhaseDiagram.Decay.Flat (density)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p L r : ℝ}

private theorem far_step (hi : Mesh.Input ν) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∀ R : ℕ, 16 ≤ a * R → ∀ x w : Site, a * R ≤ dist x 0 →
      20 * dist w 0 ≤ a * R →
      |spinTwoPoint ν (x+w) - spinTwoPoint ν x| ≤ 5 * pointDecayConstant * (16/a)^4 * (dist w 0 / R) * density ν R := by
  have hg := hi.positive.twoPoint_nonneg
  have hC := pointDecayConstant_pos
  intro R hR x w hx hw
  have hR0 : (0:ℝ) < R := by
    by_contra h
    nlinarith [not_lt.mp h]
  let b := ⌊a * R / 8⌋₊
  have hb1 : (b:ℝ) ≤ a * R / 8 := Nat.floor_le (by positivity)
  have hb2 : a * R / 16 ≤ b := by
    have := Nat.lt_floor_add_one (a * R / 8)
    simp only [b]
    linarith
  have hb0 : (0:ℝ) < b := by linarith
  have hbR : b ≤ R := by
    have : (b:ℝ) ≤ R := by nlinarith
    exact_mod_cast this
  have hX := susceptibility_mono hg hbR
  have hX0 := susceptibility_pos hg R
  have hX1 := (susceptibility_pos hg b).le
  have hM (y : Site) (hy : (b:ℝ) ≤ dist y 0) :=
    spinTwoPoint_decay hi.reflected hi.symmetric hg (l := b) (by exact_mod_cast hb0) hy
  have h := spinTwoPoint_displacement (x := x) (w := w) hi.reflected hi.symmetric hg
    (by positivity) hM (by linarith)
  refine h.trans ?_
  have h1 : pointDecayConstant * susceptibility ν b / (b:ℝ)^3 / ((b:ℝ)+1) ≤
      pointDecayConstant * susceptibility ν R / (a * R / 16)^4 := by
    rw [div_div]
    refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hX hC.le) (by positivity) ?_
    calc (a * R / 16)^4 = (a * R / 16)^3 * (a * R / 16) := by ring
      _ ≤ (b:ℝ)^3 * ((b:ℝ)+1) := mul_le_mul (pow_le_pow_left₀ (by positivity) hb2 3)
          (by linarith) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  unfold density
  field_simp

private theorem small_box (hν : Mesh.Input ν)
    (hp : 1 ≤ p) (hL : 0 < L) {n : ℕ} (hg : Charge.Regular (boxSum ν) p L n)
    (hr : 0 < r) (hr' : r ≤ 1/3) (hn : 16 ≤ r * n) :
    boxSum ν ⌈2 * r * n⌉₊ ≤ L * (3*r) * boxSum ν n := by
  have hn' : 0 < (n:ℝ) := pos_of_mul_pos_right (by linarith only [hn]) hr.le
  let m := ⌈2 * r * n⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm' : (m:ℝ) ≤ 3 * r * n := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * r * n)
    dsimp only [m]
    linarith only [h, hn]
  have hmn : (m:ℝ) ≤ n :=
    hm'.trans (mul_le_of_le_one_left hn'.le (by linarith only [hr']))
  have hpow := Real.rpow_le_rpow_of_exponent_ge
    (div_pos (Nat.cast_pos.mpr hm) hn') ((div_le_one hn').mpr hmn) hp
  rw [Real.rpow_one] at hpow
  exact (hg m hm (Nat.cast_le.mp hmn)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hpow.trans ((div_le_iff₀ hn').mpr hm')) hL.le)
    (susceptibility_pos hν.positive.twoPoint_nonneg _).le)

private theorem near_row (hν : Mesh.Input ν) {x x' : Site}
    {D : Finset Site} {n : ℕ} (hD : ∀ y ∈ D, dist y x ≤ r*n)
    (hx : dist x x' ≤ r*n) :
    (∑ y ∈ D, |twoPoint ν (y-x') - twoPoint ν (y-x)|) ≤
      2 * boxSum ν ⌈2 * r * n⌉₊ := by
  have hnn : ∀ x, 0 ≤ twoPoint ν x := hν.positive.twoPoint_nonneg
  have hm {v : Site} (hv : dist x v ≤ r*n) :
      ∑ y ∈ D, twoPoint ν (y-v) ≤ boxSum ν ⌈2 * r * n⌉₊ := by
    refine sum_spinTwoPoint_le hnn fun y hy => ?_
    rw [mem_box_norm, ← dist_eq_norm]
    exact (dist_triangle y x v).trans ((add_le_add (hD y hy) hv).trans
      ((show r*n + r*n = 2*r*n by ring).le.trans (Nat.le_ceil _)))
  rw [two_mul]
  refine le_trans ?_ (add_le_add (hm hx) (hm (v := x) (by
    rw [dist_self]
    exact dist_nonneg.trans hx)))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun y _ =>
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hnn _),abs_of_nonneg (hnn _)])

theorem row_modulus (hp : 1 ≤ p) (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ a : Spacing in atBot, ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)},
      Mesh.Input ν → Charge.Regular (boxSum ν) p L (meshRadius a) → ∀ x x' : Site,
      dist (location a x) (location a x') ≤ δ →
      ∑ y ∈ board a, |twoPoint ν (y-x') - twoPoint ν (y-x)| ≤
        ε * boxSum ν (meshRadius a) := by
  let r := min (1/3) (ε / (12 * L))
  have hr : 0 < r := by unfold r; positivity
  have hrs : r ≤ 1/3 := min_le_left _ _
  have hc : r * (12*L) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let K := 5 * pointDecayConstant * (16/r)^4
  have hK : 0 < K := by
    have := pointDecayConstant_pos
    unfold K
    positivity
  let δ := min (r/40) (ε/(8788*K))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδr : δ ≤ r/40 := min_le_left _ _
  have hδK : δ * (8788*K) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have ht : Tendsto (fun a => r * (meshRadius a : ℝ)) atBot atTop :=
    (tendsto_natCast_atTop_atTop.comp mesh_grows).const_mul_atTop hr
  refine ⟨δ,hδ,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 16)] with a ha ν hν hg x x' hx
  let n := meshRadius a
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (meshRadius_pos a)
  have hX : 0 < boxSum ν n := susceptibility_pos hν.positive.twoPoint_nonneg n
  have hu : dist x x' / (n:ℝ) ≤ 2*δ := by
    rw [distance] at hx
    rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left (inv_meshRadius_le a) dist_nonneg).trans ?_
    linarith only [hx]
  have hv : 20 * dist x x' ≤ r * n := by
    rw [← div_le_iff₀ hn, mul_div_assoc]
    linarith only [hu,hδr]
  rw [← Finset.sum_filter_add_sum_filter_not (board a) (fun y => dist y x ≤ r*n)]
  have he := near_row hν (D := (board a).filter fun y => dist y x ≤ r*n)
    (x := x) (x' := x') (n := n) (r := r) (fun _ hy => (Finset.mem_filter.mp hy).2)
    (by linarith only [hv,dist_nonneg (x := x) (y := x')])
  refine le_trans (add_le_add (d := 2197 * (n:ℝ)^3 *
    (K * (2*δ) * (boxSum ν n / (n:ℝ)^3))) he ?_) ?_
  · let D := (board a).filter fun y => ¬dist y x ≤ r*n
    have hD : (D.card : ℝ) ≤ 2197 * (n:ℝ)^3 :=
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (board_card a)
    have hstep (y) (hy : y ∈ D) :
        |twoPoint ν (y-x') - twoPoint ν (y-x)| ≤ K * (2*δ) * (boxSum ν n / (n:ℝ)^3) := by
      have hy' := le_of_not_ge (Finset.mem_filter.mp hy).2
      have hl := far_step hν hr (by linarith only [hrs]) n ha (y-x) (x-x') (by rw [dist_zero_right, ← dist_eq_norm]; exact hy')
        (by rw [dist_zero_right, ← dist_eq_norm]; exact hv)
      rw [sub_add_sub_cancel,dist_zero_right, ← dist_eq_norm] at hl
      exact hl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hK.le)
        (show 0 ≤ boxSum ν n / (n:ℝ)^3 by positivity))
    have hsum := Finset.sum_le_card_nsmul D _ _ hstep
    rw [nsmul_eq_mul] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_right hD (by positivity))
  · have hnear := small_box hν hp hL hg hr hrs ha
    have hfar : 2197 * (n:ℝ)^3 * (K * (2*δ) * (boxSum ν n / (n:ℝ)^3)) =
        δ * (8788*K) / 2 * boxSum ν n := by
      field_simp
      ring
    rw [hfar]
    change 2 * boxSum ν ⌈2 * r * n⌉₊ + _ ≤ ε * boxSum ν n
    linarith only [hnear,mul_le_mul_of_nonneg_right hc hX.le,
      mul_le_mul_of_nonneg_right hδK hX.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth
end
