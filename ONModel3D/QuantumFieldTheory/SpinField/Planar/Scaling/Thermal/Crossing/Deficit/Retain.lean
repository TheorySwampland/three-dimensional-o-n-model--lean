module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Annulus
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Record
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Comparison

/-! A lower bound for the axial fraction propagates across a
doubling by charging the new annulus to the old axial value. A
single late record starts the induction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Filter NonGaussian Threshold
open IntegerCharge.Growth.Price (shell_sum)

variable {ν : Collision.State} {c : ℝ}

private theorem retain (hν : IsFreeBoundaryState betaChi ν) (hc : 0 < c)
    (hc' : c ≤ 1/216) {n : ℕ} (hn : 0 < n)
    (ha : c * boxDensity ν n ≤ axial ν n) (hb : axial ν n ≤ 4 * axial ν (2*n)) :
    c * boxDensity ν (2*n) ≤ axial ν (2*n) := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd : boxDensity ν (2*n) ≤ boxDensity ν n / 8 + 27 * axial ν n := by
    have hs := shell_sum hν (m := n) (R := 2*n) (by omega) (by omega)
    rw [boxDensity,boxDensity,div_le_iff₀ (by positivity)]
    refine hs.trans_eq ?_
    rw [Nat.cast_mul,Nat.cast_two]
    field_simp
    ring
  have hu := mul_le_mul_of_nonneg_right hc' (axial_nonneg hν n)
  linarith only [mul_le_mul_of_nonneg_left hd hc.le,ha,hb,hu]

private theorem between (hν : IsFreeBoundaryState betaChi ν) (hc : 0 < c)
    {r R : ℕ} (hr : 0 < r) (h₁ : r ≤ R) (h₂ : R ≤ 2*r)
    (h : c * boxDensity ν R ≤ axial ν R) :
    c / 8 * boxDensity ν r ≤ axial ν r := by
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hR : 0 < (R : ℝ) := Nat.cast_pos.mpr (hr.trans_le h₁)
  have hd : boxDensity ν r ≤ 8 * boxDensity ν R := by
    rw [boxDensity,boxDensity,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hu := pow_le_pow_left₀ (Nat.cast_nonneg R) (Nat.cast_le (α := ℝ) |>.mpr h₂) 3
    refine (mul_le_mul (boxSum_mono hν h₁) hu (by positivity) (boxSum_pos hν _).le).trans_eq ?_
    rw [Nat.cast_mul,Nat.cast_two]
    ring
  exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ c/8)).trans
    ((by ring : c/8 * (8 * boxDensity ν R) = c * boxDensity ν R).le.trans
      (h.trans (axial_antitone hν h₁)))

theorem density_of_step (hν : IsFreeBoundaryState betaChi ν)
    (hs : ∀ c > (0 : ℝ), ∀ᶠ n in atTop,
      c * boxDensity ν n ≤ axial ν n → axial ν n ≤ 4 * axial ν (2*n)) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c * boxDensity ν n ≤ axial ν n := by
  obtain ⟨C,hC,hb⟩ := axial_lower hν
  let c := min C (1/216)
  have hc : 0 < c := lt_min hC (by norm_num)
  have hl := (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually (hs c hc)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hl
  obtain ⟨m,hm,hm'⟩ := frequently_atTop.mp (frequently_record hν
    (by norm_num : (5/6 : ℝ) < 1)) (max 3 N)
  have ha (j : ℕ) (hj : m ≤ j) : c * boxDensity ν (2^j) ≤ axial ν (2^j) := by
    induction j, hj using Nat.le_induction with
    | base =>
      refine (mul_le_mul_of_nonneg_right (min_le_left ..)
        (boxDensity_pos hν (by positivity : 0 < (2:ℕ)^m)).le).trans ?_
      simpa only [boxDensity,Nat.cast_pow,Nat.cast_two,mul_comm 3 m,pow_mul] using
        hb m (by omega) hm'
    | succ j _ ih =>
      rw [pow_succ']
      exact retain hν hc (min_le_right ..) (by positivity) ih (hN j (by omega) ih)
  refine ⟨c/8,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2^m)] with n hn
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hm' := Nat.le_log_of_pow_le Nat.one_lt_two hn
  refine between hν hc hp (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le ?_
    (ha (Nat.log 2 n + 1) (by omega))
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hp.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
