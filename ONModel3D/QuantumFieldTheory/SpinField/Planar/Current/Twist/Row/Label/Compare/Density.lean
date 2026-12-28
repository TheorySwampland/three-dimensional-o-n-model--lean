module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing.Cost
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube

/-! An axial history with exponent below three controls the
whole box by summing the successive shells. The constant in the
lower bound is uniform at every fixed multiple of a charge record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare

open StatisticalMechanics.PhaseDiagram NonGaussian NonGaussian.NearLeg
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open Scaling.Collision (State)

open NonGaussian.Threshold (boxDensity)
open Ratio.Mark (width_same)
open StatisticalMechanics.Stiffness.Compact (box_card_le)
open Packing (density)

variable {ρ C : ℝ} {ν : State}

theorem magnetic_history (hp : 0 ≤ ρ) (hh : ρ < 3) (hC : 1 ≤ C) :
    ∃ Q > (0:ℝ), ∀ (β : Band) (j : ℕ),
      let ν := XY.freeState (β:ℝ)
      Charge.Regular (amplitude ν) (-ρ) C (2^j) → ∀ i ≤ j,
      axial ν (2^i) ≤ Q * (((2:ℝ)^j / 2^i)^ρ * axial ν (2^j)) := by
  obtain ⟨D,hD,h⟩ := history hp hh hC
  have hC' := zero_lt_one.trans_le hC
  refine ⟨D*C,by positivity,?_⟩
  intro β j ν hr i hij
  have hν := Active.band β
  have he : width ν ρ i ≤ ((2:ℝ)^j / 2^i)^ρ * (C * amplitude ν (2^j)) :=
    (Long.Range.dyadicWeight_scale (amplitude ν) ρ hij).trans
      (mul_le_mul_of_nonneg_left (width_same hr) (by positivity))
  apply le_of_mul_le_mul_left _ (hν.amplitude_pos (2^j))
  have hx : amplitude ν (2^j) * axial ν (2^i) ≤ D * width ν ρ i * axial ν (2^j) :=
    h β i j hij hr
  exact (hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hD.le)
    (hν.axial_nonneg _))).trans_eq (by ring)

private theorem shell (hν : Active ν) {r : ℕ} (hr : 1 ≤ r) :
    boxSum ν (2*r) ≤ boxSum ν r + 125*(r:ℝ)^3 * axial ν r := by
  have h := Finset.sum_sdiff (f := twoPoint ν) (Critical.Cut.box_subset
    (show r ≤ 2*r by omega))
  change ∑ x ∈ box (2*r) \ box r, twoPoint ν x + boxSum ν r = boxSum ν (2*r) at h
  rw [← h,add_comm]
  refine add_le_add le_rfl ?_
  refine (Finset.sum_le_card_nsmul _ _ (axial ν r) fun x hx => ?_).trans ?_
  · obtain ⟨i,hi⟩ : ∃ i, r < (x i).natAbs := by
      by_contra! he
      exact (Finset.mem_sdiff.mp hx).2 (Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_Icc.mpr (by specialize he i; omega))
    exact (hν.regular.le_axial x i).trans (hν.regular.axial_antitone hi.le)
  · rw [nsmul_eq_mul]
    have hc := box_card_le 2 hr
    norm_num at hc
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hc)
      (hν.axial_nonneg _)

private theorem first (ν : State) : boxSum ν 1 ≤ 27 := by
  have hc := box_card_le 1 (le_refl 1)
  norm_num at hc
  exact (Finset.sum_le_card_nsmul (box 1) (twoPoint ν) 1
    (fun x _ => (le_abs_self _).trans (abs_spinTwoPoint_le_one ν _))).trans
      (by rw [nsmul_eq_mul,mul_one]; exact_mod_cast hc)

private theorem induction_step {r x y X Y Q D : ℝ} (hy : 0 ≤ y)
    (hr : 0 ≤ r)
    (hd : 125 * Q * (2:ℝ)^ρ ≤ D * (8 - 2^ρ))
    (hxy : x = 2^ρ * y) (hX : X ≤ D * r^3 * x)
    (hY : Y ≤ X + 125*r^3 * (Q*x)) :
    Y ≤ D * (2*r)^3 * y := by
  rw [hxy] at hX hY
  linarith only [hX,hY,mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ r^3 * y)]

theorem density_le (hp : 0 ≤ ρ) (hh : ρ < 3) (hC : 1 ≤ C) :
    ∃ D > (0:ℝ), ∀ (β : Band) (j : ℕ),
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) C (2^j) →
      density β j ≤ D * axial (XY.freeState β) (2^j) := by
  obtain ⟨Q,hQ,h⟩ := magnetic_history hp hh hC
  obtain ⟨E,hE,he⟩ := bounded 0
  have hh' : (2:ℝ)^ρ < 8 := by
    refine (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hh).trans_eq ?_
    norm_num
  let D := max (27*E*Q) (125*Q*(2:ℝ)^ρ/(8-2^ρ))
  have h₀ : 27*E*Q ≤ D := le_max_left ..
  have h₁ : 125*Q*(2:ℝ)^ρ ≤ D * (8-2^ρ) :=
    (div_le_iff₀ (sub_pos.mpr hh')).mp (le_max_right ..)
  refine ⟨D,lt_of_lt_of_le (by positivity) h₀,?_⟩
  intro β j hr
  let ν := XY.freeState (β:ℝ)
  have hν := Active.band β
  let f (i : ℕ) := ((2:ℝ)^j / 2^i)^ρ * axial ν (2^j)
  have hf (i : ℕ) : 0 < f i := mul_pos (by positivity) (hν.axial_pos _)
  have aux (i : ℕ) (hi : i ≤ j) : boxSum ν (2^i) ≤ D * ((2:ℝ)^i)^3 * f i := by
    induction i with
    | zero =>
      have hg : 1 ≤ E * (Q * f 0) := (he β 0 le_rfl).trans
        (mul_le_mul_of_nonneg_left (h β j hr 0 hi) hE.le)
      rw [pow_zero,pow_zero,one_pow,mul_one]
      refine (first ν).trans ?_
      linarith only [hg,mul_le_mul_of_nonneg_right h₀ (hf 0).le]
    | succ i ih =>
      have hh : f i = 2^ρ * f (i+1) := by
        unfold f
        rw [← mul_assoc,← Real.mul_rpow zero_le_two (by positivity),pow_succ']
        rw [← mul_div_assoc,mul_div_mul_left _ _ two_ne_zero]
      have hs := shell hν (one_le_pow₀ one_le_two : 1 ≤ (2:ℕ)^i)
      rw [Nat.cast_pow,Nat.cast_two] at hs
      rw [pow_succ' (2:ℕ) i,pow_succ' (2:ℝ) i]
      refine induction_step (hf _).le (by positivity) h₁ hh (ih (by omega)) ?_
      exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h β j hr i (by omega))
        (by positivity)))
  have ha := aux j le_rfl
  change boxDensity ν (2^j) ≤ D * axial ν (2^j)
  rw [boxDensity,Nat.cast_pow,Nat.cast_two,div_le_iff₀ (by positivity)]
  unfold f at ha
  rw [div_self (by positivity : (2:ℝ)^j ≠ 0),Real.one_rpow,one_mul] at ha
  exact ha.trans_eq (by ring)

theorem multiple (hp : 0 ≤ ρ) (hh : ρ < 3) (hC : 1 ≤ C) (L : ℕ) :
    ∃ c > (0:ℝ), ∀ (β : Band) (j : ℕ),
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) C (2^j) →
      ∀ y ∈ box (L*2^j), c * density β j ≤ twoPoint (XY.freeState β) y := by
  obtain ⟨D,hD,hd⟩ := density_le hp hh hC
  obtain ⟨K,hK,hk⟩ := outside hp hh hC L
  let e := axial (XY.freeState (betaChi/2)) (3*L*2^7)
  have he : 0 < e := free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) _
  let M := max K e⁻¹
  have hM := hK.trans_le (show K ≤ M from le_max_left ..)
  refine ⟨(D*M)⁻¹,by positivity,?_⟩
  intro β j hr y hy
  have hν := Active.band β
  have hn := hν.twoPoint_nonneg y
  rw [inv_mul_eq_div,div_le_iff₀' (by positivity),mul_assoc]
  refine (hd β j hr).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
  rcases le_total 7 j with hj|hj
  · exact (hk β j hj hr y hy).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hn)
  have hy' : e ≤ twoPoint (XY.freeState β) y := by
    have hu := hν.magnetic_order.axis_le ((Charge.Cube.l1_le hy).trans
      (show 3*(L*2^j) ≤ 3*L*2^7 by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj)))
    exact (StatisticalMechanics.PhaseDiagram.Threshold.free_twoPoint_mono
      (half_pos NonGaussian.Threshold.betaChi_pos).le β.property.1 _).trans hu
  exact ((le_abs_self _).trans (abs_spinTwoPoint_le_one (XY.freeState β) _)).trans
    ((inv_mul_cancel₀ he.ne').symm.le.trans
      (mul_le_mul (le_max_right ..) hy' he.le hM.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare
