module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Background
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Interior
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube

/-! Positive magnetic exponents, including those below one. A fixed
fraction is first chosen to remove at most half the mass. A second
change of scale with a larger comparison constant yields an arbitrary
fixed short-distance gain. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry

open Collision (State)
open Collision.Fusion (A)
open Return (Active)
open NonGaussian Threshold Filter
open Critical (pointDecayConstant pointDecayConstant_pos slidingConstant slidingConstant_pos)
open scoped Topology

variable {ν : State} {p C L : ℝ}

private theorem half_shell (hp : 0 < p) (C : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ k : ℕ, 5 ≤ k ∧ ∀ {ν : State}, Active ν → ∀ i, k ≤ i →
      Charge.Regular (boxSum ν) p C (2^i) →
        (1/54) * A ν (2^i) ≤ axial ν (m * 2^(i-k)) := by
  have ht : Tendsto (fun k : ℕ => (m:ℝ)/2^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hu := (ht.rpow_const (.inr hp.le)).const_mul C
  rw [Real.zero_rpow hp.ne',mul_zero] at hu
  have hv := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)
  obtain ⟨k,hk,hk',hk''⟩ := ((eventually_ge_atTop 5).and
    ((hv.eventually_ge_atTop m).and (hu.eventually_le_const (by norm_num : (0:ℝ)<1/2)))).exists
  refine ⟨k,hk,fun {ν} hν i hi hr => ?_⟩
  have he : (2:ℕ)^k * 2^(i-k) = 2^i := by rw [← pow_add,Nat.add_sub_of_le hi]
  have hs := (Nat.mul_le_mul_right (2^(i-k)) hk').trans_eq he
  refine Record.Axis.regular_shell hν.regular (one_le_pow₀ one_le_two) hs ?_
  have hf : (↑(m * 2^(i-k):ℕ):ℝ) / (2^i:ℕ) = (m:ℝ) / 2^k := by
    simp only [← he,Nat.cast_mul,Nat.cast_pow,Nat.cast_two]
    exact mul_div_mul_right _ _ (by positivity)
  have ha := hr _ (Nat.mul_pos hm (pow_pos (by decide) _)) hs
  rw [hf] at ha
  exact ha.trans ((mul_le_mul_of_nonneg_right hk'' (hν.boxSum_pos _).le).trans_eq (by ring))

theorem lower_pos (hp : 0 < p) (_hC : 1 ≤ C) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j : ℕ in atTop, ∀ {ν : State}, Active ν →
      Charge.Regular (boxSum ν) p C (2^j) →
      ∀ z ∈ box (m * 2^j), A ν (2^j) ≤ K * twoPoint ν z := by
  obtain ⟨k,_,hs⟩ := half_shell hp C (m := 2) (by decide)
  have hd := pointDecayConstant_pos
  obtain ⟨c,hc,h⟩ := Record.Axis.regular_propagate (a := 1/54)
    (b := pointDecayConstant * (↑(2^k:ℕ):ℝ)^3) (by norm_num) (by positivity) (3*m*2^k)
  refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
  filter_upwards [eventually_ge_atTop k] with j hj ν hν hr z hz
  have he : (2:ℕ)^k * 2^(j-k) = 2^j := by rw [← pow_add,Nat.add_sub_of_le hj]
  have ht : 2^(j-k) ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hu := Record.Axis.inner_upper hν.regular (one_le_pow₀ one_le_two) ht he.ge
  have hv := h hν.regular (one_le_pow₀ one_le_two) (hν.A_pos (by positivity)) hu (hs hν j hj hr)
  rw [mul_assoc (3*m),he,mul_assoc] at hv
  rw [← inv_mul_le_iff₀ (inv_pos.mpr hc),inv_inv]
  exact hv.trans (hν.magnetic_order.axis_le (Charge.Cube.l1_le hz))

theorem smaller (hν : Active ν) (hp : 0 < p) (hC : 1 ≤ C)
    {m R : ℕ} (hm : 0 < m) (hR : 0 < R)
    (h : Charge.Regular (boxSum ν) p C (m*R)) :
    Charge.Regular (boxSum ν) p (C * (slidingConstant * (m:ℝ)^2)) R := by
  intro r hr hr'
  have ht : R ≤ m*R := Nat.le_mul_of_pos_left _ hm
  have hd : (r:ℝ) / (m*R:ℕ) ≤ r / (R:ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (Nat.cast_le.mpr ht)
  have he := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hd hp.le)
    (zero_le_one.trans hC)
  have hc := zero_lt_one.trans_le hC
  exact (h r hr (hr'.trans ht)).trans ((mul_le_mul he (Ratio.Window.box_multiple hν hR hm)
    (hν.boxSum_pos _).le (by positivity)).trans_eq (by ring))

theorem gain_pos (hp : 0 < p) (hC : 1 ≤ C) (hL : 0 < L) :
    ∃ d : ℕ, 5 ≤ d ∧ ∀ {ν : State}, Active ν → ∀ i, d ≤ i →
      Charge.Regular (boxSum ν) p C (2^i) →
        ∀ z ∈ box (6 * 2^(i-d)), L * A ν (2^i) ≤ twoPoint ν z := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨b,hb⟩ := (ht.eventually_ge_atTop (54 * slidingConstant * L)).exists
  obtain ⟨k,hk,hs⟩ := half_shell hp (C * (slidingConstant * (↑(2^b:ℕ):ℝ)^2))
    (m := 18) (by decide)
  refine ⟨b+k,by omega,fun {ν} hν i hi hr z hz => ?_⟩
  have he : (2:ℕ)^b * 2^(i-b) = 2^i := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  have hm := smaller hν hp hC (by positivity : 0 < (2:ℕ)^b)
    (by positivity : 0 < (2:ℕ)^(i-b)) (by rwa [he])
  have hax := hs hν (i-b) (by omega) hm
  rw [Nat.sub_sub] at hax
  refine le_trans ?_ (hax.trans (hν.magnetic_order.axis_le
    ((Charge.Cube.l1_le hz).trans (by omega))))
  have hl := Ratio.Mark.density_slide hν (by positivity : 0 < (2:ℕ)^(i-b))
    (by positivity : 0 < (2:ℕ)^b)
  rw [he,Nat.cast_pow,Nat.cast_two] at hl
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^b)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hl hL.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hb (hν.A_pos (by positivity : 0 < (2:ℕ)^(i-b))).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry
