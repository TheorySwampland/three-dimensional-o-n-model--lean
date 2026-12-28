module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.History
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Mirror.Square

/-! Uniform three-site bound for the endpoint annulus. It uses
only superlinear ordinary growth and the dyadic record estimates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open NonGaussian Threshold Qualification Bridge Thermal.Length
open Charge.Tail (radius)
open IntegerCharge.Growth.History (State)
open Critical (slidingConstant slidingConstant_pos)

variable {ν : State} {V : Annulus} {p A : ℝ} {i j D : ℕ}

theorem inside_scale (hm : 20 ≤ V.a * 2^V.L) (hi : i + V.L ≤ j) :
    (2:ℝ)^i ≤ V.a/2 * 2^j := by
  have ha : 0 < V.a := pos_of_mul_pos_left (zero_lt_one.trans_le V.room) (by positivity)
  calc
    _ ≤ (V.a/2 * 2^V.L) * 2^i := le_mul_of_one_le_left (by positivity) (by linarith only [hm])
    _ = V.a/2 * 2^(i+V.L) := by rw [add_comm,pow_add,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hi) (by positivity)

private theorem density_at (hν : IsFreeBoundaryState betaChi ν)
    {c : ℝ} (hc : 0 < c)
    (hd : ∀ r : ℕ, 1 ≤ r → c * boxDensity ν r ≤ axial ν (2^D*r))
    {v : Site} (hv : (2:ℝ)^i ≤ ‖v‖) (hj : j ≤ i + D) :
    boxDensity ν (radius v) ≤ (slidingConstant/c) * axial ν (2^j) := by
  have hx : 1 ≤ (2:ℕ)^i := one_le_pow₀ one_le_two
  have hy : (2:ℕ)^i ≤ radius v := by
    rw [← NearLeg.cast_radius] at hv
    exact_mod_cast hv
  have hz := Axis.density_upper hν hx hy
  have hs := (hd (2^i) hx).trans (axial_antitone hν
    (show (2:ℕ)^j ≤ 2^D * 2^i by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)))
  have he : ((2^i:ℕ):ℝ) / radius v ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (hx.trans hy))).mpr (Nat.cast_le.mpr hy)
  have hm := mul_le_of_le_one_right slidingConstant_pos.le he
  refine (hz.trans (mul_le_mul_of_nonneg_right hm (boxDensity_pos hν hx).le)).trans ?_
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hc).mpr hs) slidingConstant_pos.le

theorem three_site (hν : IsFreeBoundaryState betaChi ν)
    (hp : 1 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hm : 20 ≤ V.a * 2^V.L) :
    ∃ U : ℝ, 0 < U ∧ ∀ j ≥ V.L, ∀ x, ∀ e ∈ ends (V.a/2) (V.A+V.a/2) j x,
      fourPoint ν e.1 e.2 x x ≤ U * amplitude ν (2^j) * axial ν (2^j) := by
  obtain ⟨q,hq,hq'⟩ := exists_between hp
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between (show max 0 (4-q) < 3 from
    max_lt (by norm_num) (by linarith only [hq]))
  have hr := (le_max_left ..).trans hρ.le
  obtain ⟨L,hL⟩ := close_record hν hq' hA hg
  obtain ⟨B,hB,hb⟩ := width_near hν hq hr hρ' ((le_max_right ..).trans_lt hρ) (L + V.L)
  obtain ⟨Z,hZ,hz⟩ := NearLeg.control hν hr hρ'
  obtain ⟨c,hc,hd⟩ := Axis.density_lower hν hp.le hA hg (2^(L + V.L))
  have hZ' := zero_lt_one.trans_le hZ
  have hs := slidingConstant_pos
  refine ⟨Z * (slidingConstant/c) * B,by positivity,fun j hj x e he => ?_⟩
  obtain ⟨i,hi,hi',hrc⟩ := hL (j-V.L)
  obtain ⟨_,hu,hv⟩ := Finset.mem_filter.mp he
  have ht := inside_scale hm (show i+V.L ≤ j by omega)
  have hw := hb i j (by omega) hrc
  have hy := density_at (j := j) hν hc hd (ht.trans hv.1) (by omega)
  rw [fourPoint_swap,NearLeg.Mirror.center hν]
  exact ((hz i _ _ (ht.trans hu.1) (ht.trans hv.1)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hy hZ'.le) hw (NearLeg.width_pos hν _ _).le
      (by have := axial_pos hν (2^j); positivity))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
