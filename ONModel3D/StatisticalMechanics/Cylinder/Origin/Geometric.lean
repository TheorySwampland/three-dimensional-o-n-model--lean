module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Geometric
import Mathlib.Tactic

/-! A quantitative doubling bound on all even widths transfers an
ordinary limit to the same power rate, for every positive exponent. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Origin

open Filter
open Shape (widths)
open Excess (upper)
open scoped Topology

theorem geometric {f : ℕ+ → ℝ} {p m C : ℝ} (hp : 0 < p)
    (hf : Tendsto f widths (𝓝 m)) (hC : 0 < C)
    (hj : ∀ᶠ L in widths, |f (2*L) - f L| ≤ C * (L.val:ℝ)^(-p)) :
    ∃ K > (0:ℝ), ∀ᶠ L in widths, |f L - m| ≤ K * (L.val:ℝ)^(-p) := by
  let q := (2:ℝ)^p
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) hp
  let D := C / (1 - q⁻¹)
  have hd : 0 < 1 - q⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  have hD : 0 < D := div_pos hC hd
  have hu := Excess.upper_pos p
  have hs : ∀ᶠ L in widths, |f (2*L) - f L| ≤ D / upper p L - D / upper p (2*L) := by
    filter_upwards [hj] with L hL
    refine Shape.orbit_step hu (Shape.upper_twice p) hq ?_
    rw [abs_mul,abs_of_pos (hu L),show D * (1-q⁻¹) = C by exact div_mul_cancel₀ C hd.ne']
    rw [Real.rpow_neg (Shape.width_pos L).le] at hL
    refine (mul_le_mul_of_nonneg_left hL (hu L).le).trans_eq ?_
    change upper p L * (C * (upper p L)⁻¹) = C
    rw [mul_left_comm,mul_inv_cancel₀ (hu L).ne',mul_one]
  obtain ⟨R,hR⟩ := eventually_atTop.mp (Shape.eventually_width.mp hs)
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [Shape.even,(eventually_ge_atTop R).filter_mono Shape.widths_le]
    with L hL hr
  obtain ⟨P,hP⟩ := eventually_atTop.mp (Shape.eventually_width.mp
    (Metric.tendsto_nhds.mp hf _ (div_pos hD (hu L))))
  obtain ⟨-,he,hstep⟩ := Shape.orbit_bound (fun U hU => hR U (hr.trans hU)) hL P.val
  have hlarge : P ≤ 2^P.val * L := by
    change P.val ≤ ((2^P.val * L : ℕ+).val)
    rw [PNat.mul_coe,PNat.pow_coe]
    exact (Nat.lt_two_pow_self : P.val < 2^P.val).le.trans (Nat.le_mul_of_pos_right _ L.pos)
  have hlim := hP _ hlarge he
  rw [Real.dist_eq] at hlim
  rw [abs_sub_comm] at hstep
  refine (abs_sub_le _ (f (2^P.val * L)) _).trans ?_
  refine (add_le_add (hstep.trans (sub_le_self _ (div_pos hD (hu _)).le)) hlim.le).trans_eq ?_
  rw [Real.rpow_neg (Shape.width_pos L).le,upper]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Origin
