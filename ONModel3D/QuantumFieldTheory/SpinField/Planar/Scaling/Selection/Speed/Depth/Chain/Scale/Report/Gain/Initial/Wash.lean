module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Observe
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Projection
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Conditional averaging of the mixed contrast preserves small
exceptional mass with an explicit loss in the threshold. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Finset
open Meet (Pair contrast)
open Meet.Sparse (Observation)
open scoped Classical

private def mixed (P : Pair) (x : P.Ω) := (P.p x + P.q x) / 2

private def badAtoms (P : Pair) (u : ℝ) :=
  P.atoms.filter fun x => u < |contrast (P.p x) (P.q x)|

private theorem mixed_nonneg (P : Pair) {x : P.Ω} (hx : x ∈ P.atoms) : 0 ≤ mixed P x :=
  div_nonneg (add_nonneg (P.left x hx) (P.right x hx)) zero_le_two

private theorem mixed_contrast (P : Pair) {x : P.Ω} (hx : x ∈ P.atoms) :
    mixed P x * contrast (P.p x) (P.q x) = (P.p x - P.q x) / 2 := by
  calc
    _ = mixed P x * (1 + contrast (P.p x) (P.q x)) - mixed P x := by ring
    _ = _ := by
      rw [mixed, mix_shift (P.left x hx) (P.right x hx)]
      ring

theorem badMass_observation {P T : Pair} {Z : P.Ω → ℝ} {W : T.Ω → ℝ}
    (ho : Observation P T Z W) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    badMass T v ≤ badMass P u / (v - u) := by
  obtain ⟨K, hK, hrow, hdata⟩ := ho
  have hmix (y : T.Ω) (hy : y ∈ T.atoms) :
      mixed T y = ∑ x ∈ P.atoms, mixed P x * K x y := by
    rw [mixed, (hdata y hy).1, (hdata y hy).2.1, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun x _ => by unfold mixed; ring
  have hcontrast (y : T.Ω) (hy : y ∈ T.atoms) :
      mixed T y * contrast (T.p y) (T.q y) =
        ∑ x ∈ P.atoms, mixed P x * K x y * contrast (P.p x) (P.q x) := by
    rw [mixed_contrast T hy, (hdata y hy).1, (hdata y hy).2.1, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun x hx => ?_
    rw [mul_right_comm (mixed P x), mixed_contrast P hx]
    ring
  have htail (y : T.Ω) (hy : y ∈ badAtoms T v) :
      (v - u) * mixed T y ≤ ∑ x ∈ badAtoms P u, mixed P x * K x y := by
    obtain ⟨hy, hb⟩ := mem_filter.mp hy
    have hcomm (x : P.Ω) (hx : x ∈ P.atoms) : 0 ≤ mixed P x * K x y :=
      mul_nonneg (mixed_nonneg P hx) (hK x hx y hy)
    have hsum :
        mixed T y * |contrast (T.p y) (T.q y)| ≤
          u * mixed T y + ∑ x ∈ badAtoms P u, mixed P x * K x y := calc
      _ = |∑ x ∈ P.atoms, mixed P x * K x y * contrast (P.p x) (P.q x)| := by
        rw [← hcontrast y hy, abs_mul, abs_of_nonneg (mixed_nonneg T hy)]
      _ ≤ ∑ x ∈ P.atoms, mixed P x * K x y * |contrast (P.p x) (P.q x)| := by
        refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x hx => ?_)
        rw [abs_mul, abs_of_nonneg (hcomm x hx)]
      _ ≤ ∑ x ∈ P.atoms, (mixed P x * K x y * u +
          if u < |contrast (P.p x) (P.q x)| then mixed P x * K x y else 0) := by
        apply sum_le_sum
        intro x hx
        by_cases h : u < |contrast (P.p x) (P.q x)|
        · rw [ite_eq_left h]
          exact (mul_le_of_le_one_right (hcomm x hx)
            (abs_contrast_le_one (P.left x hx) (P.right x hx))).trans
            (le_add_of_nonneg_left (mul_nonneg (hcomm x hx) hu))
        · rw [ite_eq_right h, add_zero]
          exact mul_le_mul_of_nonneg_left (le_of_not_gt h) (hcomm x hx)
      _ = _ := by rw [sum_add_distrib, ← sum_mul, ← hmix y hy, mul_comm (mixed T y), badAtoms, sum_filter]
    have hmul := mul_le_mul_of_nonneg_left hb.le (mixed_nonneg T hy)
    rw [sub_mul]
    linarith only [hsum, hmul]
  apply (le_div_iff₀ (sub_pos.mpr huv)).mpr
  calc
    _ = ∑ y ∈ badAtoms T v, (v - u) * mixed T y := by
      change (∑ y ∈ badAtoms T v, mixed T y) * (v - u) = _
      rw [mul_comm, mul_sum]
    _ ≤ ∑ y ∈ badAtoms T v, ∑ x ∈ badAtoms P u, mixed P x * K x y :=
      sum_le_sum htail
    _ = ∑ x ∈ badAtoms P u, mixed P x * ∑ y ∈ badAtoms T v, K x y := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      have hx' := (mem_filter.mp hx).1
      apply mul_le_of_le_one_right (mixed_nonneg P hx')
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y hy _ =>
        hK x hx' y hy).trans (hrow x hx')

theorem wash_observation {P T : Pair} {Z : P.Ω → ℝ} {W : T.Ω → ℝ}
    (ho : Observation P T Z W) {d τ : ℝ} {M : ℕ}
    (hd : 0 < d) (hd' : d ≤ 1) (hτ : τ ≤ 1/4)
    (hsmall : d ^ (τ / 2) ≤ 1/2) (hM : 1 ≤ M)
    (hb : badMass P (d ^ τ) ≤ d ^ (2 * M)) :
    badMass T (d ^ (τ / 2)) ≤ d ^ M := by
  let v := d ^ (τ / 2)
  have hv : 0 < v := Real.rpow_pos_of_pos hd _
  have he : v ^ 2 = d ^ τ := by
    unfold v
    rw [← Real.rpow_mul_natCast hd.le]
    norm_num
  have hsub : v ^ 2 < v := by
    rw [pow_two]
    exact mul_lt_of_lt_one_right hv (hsmall.trans_lt (by norm_num))
  have h₁ : d ^ M ≤ d := by
    simpa only [pow_one] using pow_le_pow_of_le_one hd.le hd' hM
  have h₂ : d ≤ v ^ 2 := by
    calc
      d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
      _ ≤ d ^ τ := Real.rpow_le_rpow_of_exponent_ge hd hd' (hτ.trans (by norm_num))
      _ = v ^ 2 := he.symm
  have h₃ : v ^ 2 ≤ v - v ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hsmall (le_of_lt hv)
    change v * v ≤ v * (1 / 2) at hm
    rw [pow_two]
    linarith only [hm]
  have huv : d ^ τ < v := he ▸ hsub
  have ha := badMass_observation ho (Real.rpow_nonneg hd.le τ) huv
  refine ha.trans ((div_le_div_of_nonneg_right hb (sub_nonneg.mpr huv.le)).trans ?_)
  apply (div_le_iff₀ (sub_pos.mpr huv)).mpr
  rw [show 2 * M = M + M by omega, pow_add, ← he]
  exact mul_le_mul_of_nonneg_left (h₁.trans (h₂.trans h₃)) (pow_nonneg hd.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
