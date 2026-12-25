module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Shell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Volume.Form
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Growth
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame.Amplitude
import Mathlib.Tactic.Linarith

/-! Admissible outer windows of reconnect/backward.md exist at all large radii once the
height constant is large. The normalized indicator of the shell is one of them, since
the two-point function in the shell is comparable with its axial value. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine

open Filter MeasureTheory
open Threshold (BoundaryState)
open Tensor (point)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {a b : ℝ}

theorem norm_point_add {R : ℕ} (x y : Site) : ‖point R (x + y)‖ ≤ ‖point R x‖ + ‖point R y‖ := by
  have h : point R (x + y) = point R x + point R y := by
    ext k
    simp only [point, PiLp.add_apply, Pi.add_apply]
    push_cast
    ring
  rw [h]
  exact norm_add_le _ _

/-- The shell contains a fixed part of the sites of its cube. -/
theorem exists_card (ha : 0 < a) (hab : a < b) {m : ℕ} (hm : b ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∃ S ⊆ box (m * R),
      (∀ x ∈ S, a ≤ ‖point R x‖ ∧ ‖point R x‖ ≤ b) ∧ c * (R : ℝ) ^ 3 ≤ S.card := by
  classical
  let s := (b - a) / 8
  have hs : 0 < s := by have := sub_pos.mpr hab; positivity
  refine ⟨(s / 2) ^ 3, by positivity, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / s),
    eventually_gt_atTop 0] with R hR hR₀
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR₀
  have hsR : 2 ≤ s * R := by rwa [div_le_iff₀' hs] at hR
  let d := (a + b) / 2
  have hd : 0 < d := half_pos (add_pos ha (ha.trans hab))
  let k := ⌊d * R⌋₊
  let t := ⌊s * R⌋₊
  have hk₁ : (k : ℝ) ≤ d * R := Nat.floor_le (by positivity)
  have hk₂ : d * R < k + 1 := Nat.lt_floor_add_one _
  have ht₁ : (t : ℝ) ≤ s * R := Nat.floor_le (by positivity)
  have ht₂ : s * R < t + 1 := Nat.lt_floor_add_one _
  have hbound (y : Site) (hy : y ∈ box t) :
      a ≤ ‖point R (axis k + y)‖ ∧ ‖point R (axis k + y)‖ ≤ b := by
    have h₁ : ‖point R (axis k)‖ = k / R := by
      have h₂ := Frame.point_scale hR₀ (axis k)
      rw [Frame.point_axis] at h₂
      rw [eq_div_iff hR'.ne', h₂, mul_comm]
    have h₂ : ‖point R y‖ ≤ 2 * s := by
      refine (Flat.norm_point_bounds hR₀ y).2.trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
      rw [div_le_iff₀ hR', dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      intro l
      rw [Pressure.box_mem_iff] at hy
      have h₃ : |y l| ≤ t := abs_le.mpr (hy l)
      rw [Int.norm_eq_abs, ← Int.cast_abs]
      exact (by exact_mod_cast h₃ : ((|y l| : ℤ) : ℝ) ≤ t).trans ht₁
    have h₃ : ‖point R (-y)‖ = ‖point R y‖ := by
      have : point R (-y) = -point R y := by
        ext l
        simp only [point, PiLp.neg_apply, Pi.neg_apply]
        push_cast
        ring
      rw [this, norm_neg]
    have h₄ := norm_point_add (R := R) (axis k) y
    have h₅ := norm_point_add (R := R) (axis k + y) (-y)
    rw [add_neg_cancel_right, h₃] at h₅
    have h₆ : (k : ℝ) / R ≤ d := (div_le_iff₀ hR').mpr hk₁
    have h₇ : d - s ≤ k / R := by
      rw [le_div_iff₀ hR']
      nlinarith
    rw [h₁] at h₄ h₅
    have h₈ : d = (a + b) / 2 := rfl
    have h₉ : s = (b - a) / 8 := rfl
    constructor <;> linarith
  refine ⟨(box t).image (axis k + ·), fun x hx => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have h₁ := (hbound y hy).2.trans hm
    refine Fintype.mem_piFinset.mpr fun l => Finset.mem_Icc.mpr (abs_le.mp ?_)
    have h₂ := (PiLp.norm_apply_le (point R (axis k + y)) l).trans h₁
    rw [point, Real.norm_eq_abs, abs_div, abs_of_pos hR', div_le_iff₀ hR'] at h₂
    exact_mod_cast h₂
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hbound y hy
  · rw [Finset.card_image_of_injective _ (add_right_injective _)]
    have h₁ : (t : ℝ) ^ 3 ≤ (box t).card := by
      exact_mod_cast QuantumFieldTheory.SpinField.Critical.cube_le_card_box t
    refine le_trans ?_ h₁
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3

theorem exists_shell (h : BoundaryState β ν) (hij : i ≠ j) (hn : Ratio.Far.Newtonian i j ν)
    (ha : 0 < a) (hab : a < b) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C, C₁ ≤ C → ∀ᶠ R : ℕ in atTop, ∃ w, IsShell i j ν a b C R w := by
  classical
  have hb : 0 < b := ha.trans hab
  obtain ⟨m, hm⟩ := exists_nat_ge b
  obtain ⟨c, hc, hS⟩ := exists_card ha hab hm
  refine ⟨2 * b / c, by positivity, fun C hC => ?_⟩
  filter_upwards [hS, hn a b (1 / (2 * b)) ha (by positivity), eventually_gt_atTop 0]
    with R hS hR hR₀
  obtain ⟨S, -, hS, hcard⟩ := hS
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR₀
  have hg := Growth.axial_pos h hij R
  let Z := ∑ x ∈ S, charge i j 1 ν x
  have hZ : c * R ^ 3 * (axial i j ν R / (2 * b)) ≤ Z := by
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun x hx => ?_
    obtain ⟨h₁, h₂⟩ := hS x hx
    have h₃ := (abs_le.mp (hR x h₁ h₂)).1
    have h₄ : 1 / b ≤ ‖point R x‖⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (ha.trans_le h₁) h₂
    have h₅ : 1 / b = 2 * (1 / (2 * b)) := by field_simp
    have h₆ : 1 / (2 * b) ≤ charge i j 1 ν x / axial i j ν R := by linarith
    rw [le_div_iff₀ hg] at h₆
    exact (by ring : axial i j ν R / (2 * b) = 1 / (2 * b) * axial i j ν R).trans_le h₆
  have hZ₀ : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have hw (x : Site) : Contact.cut S (fun _ => Z⁻¹) x = if x ∈ S then Z⁻¹ else 0 := by
    rw [Contact.cut, Finsupp.indicator_apply]
    split_ifs <;> rfl
  refine ⟨Contact.cut S fun _ => Z⁻¹, fun x => ?_, fun x hx => ?_, ?_, fun x => ?_⟩
  · rw [hw]
    split_ifs
    · exact inv_nonneg.mpr hZ₀.le
    · rfl
  · rw [hw] at hx
    exact hS x (by_contra fun hn => hx (ite_eq_right hn))
  · have hs : (Contact.cut S fun _ => Z⁻¹).support ⊆ S :=
      Finsupp.support_indicator_subset S fun _ _ => Z⁻¹
    rw [two_origin h.stationary hs, ← inv_mul_cancel₀ hZ₀.ne', Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [hw, ite_eq_left hx]
  · have h₁ : Z⁻¹ ≤ C / ((R : ℝ) ^ 3 * axial i j ν R) := by
      rw [inv_le_iff_one_le_mul₀ hZ₀, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      calc
        (R : ℝ) ^ 3 * axial i j ν R = 2 * b / c * (c * R ^ 3 * (axial i j ν R / (2 * b))) := by
          field_simp
        _ ≤ C * Z := mul_le_mul hC hZ (by positivity) (le_trans (by positivity) hC)
    rw [hw]
    split_ifs
    · exact h₁
    · exact (inv_nonneg.mpr hZ₀.le).trans h₁

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine
