module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Flow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A common relative length for every time on a translated radial path.
The inverse quarter power has an integrable singularity at the disk endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M q t L A δ C v : ℝ} {n k : ℕ}

def shortSide (n : ℕ) (L z : ℝ) := if z < L then min 1 ((L-z)/n) else 1

theorem shortSide_valid (hn : 2 ≤ n) (L z : ℝ) : shortSide n L z ∈ Ioc 0 1 := by
  unfold shortSide
  split
  · rename_i h
    exact ⟨lt_min one_pos (div_pos (sub_pos.mpr h) (by positivity)),min_le_left ..⟩
  exact ⟨zero_lt_one,le_rfl⟩

theorem shortSide_measurable (n : ℕ) (L : ℝ) : Measurable (shortSide n L) := by
  unfold shortSide
  exact Measurable.ite measurableSet_Iio
    (measurable_const.min ((measurable_const.sub measurable_id).div_const _)) measurable_const

theorem shortSide_le (hn : 2 ≤ n) {z : ℝ} (hz : z < L) (t : ℝ) :
    shortSide n L z ≤ side n (exp (t+L)) (exp (t+z)) / exp (t+z) := by
  have hp : (0:ℝ) < n := by positivity
  have hr := exp_pos (t+z)
  have hL : exp (t+z) < exp (t+L) := exp_lt_exp.mpr (by linarith)
  have he : (L-z) * exp (t+z) ≤ exp (t+L) - exp (t+z) := by
    have hu := mul_le_mul_of_nonneg_right (add_one_le_exp (L-z)) hr.le
    rw [← exp_add, show L-z+(t+z) = t+L by ring] at hu
    linarith only [hu]
  have hπ := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ π by linarith only [pi_gt_three]) (sub_nonneg.mpr hL.le)
  have hu := mul_le_mul_of_nonneg_right (show turn n ≤ 2*tan (turn n/2) by
    linarith only [(tan_bounds hn).1]) (sub_nonneg.mpr hL.le)
  rw [shortSide,ite_eq_left hz,le_div_iff₀ hr]
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le).trans (le_trans ?_ hu)
  rw [div_mul_eq_mul_div,turn,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (he.trans (by simpa only [one_mul] using hπ)) hp.le

def kernel (n : ℕ) (L z : ℝ) :=
  1 + (n:ℝ) ^ (1/4:ℝ) * (L-z) ^ (-1/4:ℝ)

theorem kernel_le (hn : 2 ≤ n) {z : ℝ} (hz : z < L) :
    shortSide n L z ^ (-1/4:ℝ) ≤ kernel n L z := by
  have hp : (0:ℝ) < n := by positivity
  have h := sub_pos.mpr hz
  rw [shortSide,ite_eq_left hz,kernel]
  rcases le_total 1 ((L-z)/n) with hu | hu
  · rw [min_eq_left hu,one_rpow]
    exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right hu,div_rpow h.le hp.le,div_eq_mul_inv,
    ← rpow_neg hp.le,neg_div,neg_neg,mul_comm]
  exact le_add_of_nonneg_left zero_le_one

theorem kernel_integral (hL : 0 < L) (hn : 2 ≤ n) :
    IntegrableOn (kernel n L) (Ioo 0 L) ∧
      (∫ z in Ioo 0 L, kernel n L z) ≤ 3 * (n:ℝ)^(1/4:ℝ) * (1+L) := by
  let p : ℝ := -1/4
  have hp : -1 < p := by unfold p; norm_num
  have hi : IntervalIntegrable (fun z => (L-z)^p) volume 0 L := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := L) hp).comp_sub_left L
    simpa only [sub_zero,sub_self] using h.symm
  have hu : IntegrableOn (fun z => (L-z)^p) (Ioo 0 L) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mp hi
  have hv : IntegrableOn (fun _ => (1 : ℝ)) (Ioo 0 L) := integrableOn_const measure_Ioo_lt_top.ne
  have he : (∫ z in Ioo 0 L, (L-z)^p) = L^(p+1)/(p+1) := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hL.le,
      intervalIntegral.integral_comp_sub_left (fun x => x^p) L,sub_self,sub_zero,
      integral_rpow (.inl hp),zero_rpow (show p + 1 ≠ 0 by linarith), sub_zero]
  refine ⟨hv.add (hu.const_mul _),?_⟩
  unfold kernel
  rw [integral_add hv (hu.const_mul _),integral_const_mul,he,
    setIntegral_const,volume_real_Ioo,sub_zero,max_eq_left hL.le,smul_eq_mul,mul_one]
  have hh : L^(p+1) ≤ 1+L := by
    rcases le_total L 1 with hl|hl
    · exact (rpow_le_one hL.le hl (by linarith)).trans (le_add_of_nonneg_right hL.le)
    exact (rpow_le_self_of_one_le hl (show p+1 ≤ 1 by unfold p; norm_num)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hr := one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/4)
  have hh' := mul_le_mul_of_nonneg_left hh (zero_le_one.trans hr)
  have hu' : p + 1 = 3/4 := by unfold p; norm_num
  rw [hu'] at hh' ⊢
  let N := (n:ℝ) ^ (1/4:ℝ)
  have hd : L ≤ N * (1+L) := by
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity : 0 ≤ 1+L) hr)
  have hm : N * (L^(3/4:ℝ) / (3/4)) ≤ 2 * (N * (1+L)) := by
    rw [← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ) < 3/4)]
    refine hh'.trans ?_
    change N * (1+L) ≤ _
    linarith only [hd,hL]
  linarith only [hd,hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
