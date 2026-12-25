module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Flux
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Rest.Dominate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Excess

/-! The defect of a bounded window on a box of the scale of its height is at most the
square of its response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Quiet

open Finset MeasureTheory
open Duration (Window two)
open Fourth (cube cube_apply cube_nonneg)
open Radial (rad mem_box_iff)
open Ratio (defect defectForm defectForm_apply defect_comm IsSource two_sum)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem charge_point (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (z : Site) :
    charge i j 1 ν z ≤ 1500 * (1 / (1 + rad z : ℝ)) := by
  rcases Nat.eq_zero_or_pos (rad z) with h0 | h0
  · rw [h0]
    refine ((le_abs_self _).trans (Growth.abs_charge_le_one hij h.stationary 1 z)).trans ?_
    norm_num
  · refine (Triangle.charge_le h i j h0 le_rfl).trans ?_
    have h1 : (1:ℝ) ≤ rad z := by exact_mod_cast h0
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- The total two-point function between a site and a box. -/
theorem charge_box (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {k : ℕ} {x : Site}
    (hx : x ∈ box (2 ^ k)) : ∑ y ∈ box (2 ^ k), charge i j 1 ν (y - x) ≤ 750000 * 4 ^ k := by
  calc _ ≤ ∑ y ∈ box (2 ^ k), 1500 * (1 / (1 + rad (y - x) : ℝ)) :=
        sum_le_sum fun y _ => charge_point h hij _
    _ = 1500 * ∑ z ∈ (box (2 ^ k)).image (· - x), 1 / (1 + rad z : ℝ) := by
        rw [sum_image fun a _ b _ hab => sub_left_injective hab, mul_sum]
    _ ≤ 1500 * ∑ z ∈ box (2 ^ (k + 1)), 1 / (1 + rad z : ℝ) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
          fun _ _ _ => by positivity) (by norm_num)
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        have h1 := Triangle.rad_sub_le y x
        have h2 := mem_box_iff.mp hy
        have h3 := mem_box_iff.mp hx
        rw [mem_box_iff, pow_succ]
        omega
    _ ≤ 1500 * (125 * 4 ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left (Radial.inverse_box (k + 1)) (by norm_num)
    _ = _ := by rw [pow_succ]; ring

/-- Domination for a signed window. -/
theorem defect_abs (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (p : Window) {f g : Window}
    (hf : ∀ x, |f x| ≤ g x) : defect i j ν p f f ≤ defect i j ν p g g := by
  have h1 : (0 : Window) ≤ g - f := fun x => by
    have := (abs_le.mp (hf x)).2
    simpa using this
  have h2 : (0 : Window) ≤ g + f := fun x => by
    have := (abs_le.mp (hf x)).1
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply]
    linarith
  have h3 := defect_nonneg h hij p h1 h2
  rw [← defectForm_apply] at h3
  have hs : defectForm i j ν p f g = defectForm i j ν p g f := defect_comm i j ν p f g
  simp only [map_sub, map_add, LinearMap.sub_apply, hs] at h3
  simp only [defectForm_apply] at h3
  linarith

theorem defect_box (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {p f : Window} {r k : ℕ}
    (hp : IsSource p r) (hr : r ≤ 2 ^ k) {c : ℝ} (hc : 0 ≤ c) (hf : f.support ⊆ box (2 ^ k))
    (hfc : ∀ x, |f x| ≤ c) : defect i j ν p f f ≤ (750000 * c * 4 ^ k) ^ 2 := by
  have hg : (0 : Window) ≤ c • cube (2 ^ k) := fun x => mul_nonneg hc (cube_nonneg _ x)
  refine (defect_abs h hij p (g := c • cube (2 ^ k)) fun x => ?_).trans
    ((defect_le_sq h hij hp.nonneg hg).trans ?_)
  · rw [Finsupp.smul_apply, smul_eq_mul, cube_apply]
    split_ifs with hx
    · rw [mul_one]
      exact hfc x
    · rw [Finsupp.notMem_support_iff.mp fun h => hx (hf h), abs_zero, mul_zero]
  have h0 (x : Site) : 0 ≤ charge i j 1 ν x := by
    rw [Growth.charge_one h.stationary h.isotropic]
    exact mul_nonneg (by positivity) (h.point x).1
  have hs : (c • cube (2 ^ k)).support ⊆ box (2 ^ k) :=
    Finsupp.support_smul.trans Finsupp.support_onFinset_subset
  rw [two_sum h.stationary]
  refine pow_le_pow_left₀ (sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hp.nonneg x) (hg y)) (h0 _)) ?_ 2
  calc _ ≤ ∑ x ∈ p.support, p x * (750000 * c * 4 ^ k) := by
        refine sum_le_sum fun x hx => ?_
        calc _ ≤ ∑ y ∈ box (2 ^ k), p x * (c * charge i j 1 ν (y - x)) := by
              refine (sum_le_sum fun y _ => ?_).trans (sum_le_sum_of_subset_of_nonneg hs
                fun y _ _ => mul_nonneg (hp.nonneg x) (mul_nonneg hc (h0 _)))
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (h0 _)) (hp.nonneg x)
              rw [Finsupp.smul_apply, smul_eq_mul, cube_apply]
              split_ifs
              · rw [mul_one]
              · rw [mul_zero]; exact hc
          _ = p x * (c * ∑ y ∈ box (2 ^ k), charge i j 1 ν (y - x)) := by rw [mul_sum, mul_sum]
          _ ≤ p x * (c * (750000 * 4 ^ k)) := by
              have hx' : x ∈ box (2 ^ k) := Ratio.box_mono hr (hp.support hx)
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (charge_box h hij hx') hc)
                (hp.nonneg x)
          _ = _ := by ring
    _ = _ := by
        have := hp.total
        rw [Finsupp.sum] at this
        rw [← sum_mul, this, one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Quiet
end
