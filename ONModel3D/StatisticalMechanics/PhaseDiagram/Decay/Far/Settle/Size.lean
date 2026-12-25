module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Quiet.Reply
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Instance

/-! The seminorm of an inner window and of a Laplace window for sources of mass one near
the origin. An inner window of the density `H / 8 ^ m` costs the inverse radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle

open Finset MeasureTheory
open Duration (Window windowed two)
open Ratio (IsSource wave bump two_sum abs_wave_le)
open Ratio.Far (level wave_support)
open Quiet (charge_box defect_box)
open QuantumFieldTheory.SpinField.OrderedPhase.Flat (curvature curvature_nonneg)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The response of a source to a bounded window on a box. -/
theorem two_box (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {p f : Window} {r k : ℕ}
    (hp : IsSource p r) (hr : r ≤ 2 ^ k) {c : ℝ} (hf0 : 0 ≤ f) (hf : f.support ⊆ box (2 ^ k))
    (hfc : ∀ x, f x ≤ c) : 0 ≤ two i j ν p f ∧ two i j ν p f ≤ 750000 * c * 4 ^ k := by
  have hc : 0 ≤ c := (hf0 0).trans (hfc 0)
  have h0 (x : Site) : 0 ≤ charge i j 1 ν x := by
    rw [Growth.charge_one h.stationary h.isotropic]
    exact mul_nonneg (by positivity) (h.point x).1
  rw [two_sum h.stationary]
  refine ⟨sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hp.nonneg x) (hf0 y)) (h0 _), ?_⟩
  calc _ ≤ ∑ x ∈ p.support, p x * (750000 * c * 4 ^ k) := by
        refine sum_le_sum fun x hx => ?_
        calc _ ≤ ∑ y ∈ box (2 ^ k), p x * (c * charge i j 1 ν (y - x)) := by
              refine (sum_le_sum fun y _ => ?_).trans (sum_le_sum_of_subset_of_nonneg hf
                fun y _ _ => mul_nonneg (hp.nonneg x) (mul_nonneg hc (h0 _)))
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hfc y) (h0 _)) (hp.nonneg x)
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

/-- An inner window of the density `H / 8 ^ m`. -/
theorem level_inner (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {p f : Window} {m : ℕ} {H : ℝ}
    (hp : IsSource p (2 ^ m / 1000)) (hf0 : 0 ≤ f) (hf : f.support ⊆ box (2 ^ m / 1000))
    (hfc : ∀ x, f x ≤ H / 8 ^ m) : level i j ν p f ≤ (1500000 * H / 2 ^ m) ^ 2 := by
  have hr : 2 ^ m / 1000 ≤ 2 ^ m := Nat.div_le_self _ _
  have hf' := hf.trans (Ratio.box_mono hr)
  have hc : 0 ≤ H / 8 ^ m := (hf0 0).trans (hfc 0)
  have h1 := defect_box h hij hp hr hc hf' fun x => (abs_of_nonneg (hf0 x)).trans_le (hfc x)
  obtain ⟨h2, h3⟩ := two_box h hij hp hr hf0 hf' hfc
  have h4 := pow_le_pow_left₀ h2 h3 2
  have e : 750000 * (H / 8 ^ m) * 4 ^ m = 750000 * H / 2 ^ m := by
    rw [show (8:ℝ) = 2 * 4 by norm_num, mul_pow]; field_simp
  rw [e] at h1 h4
  have h5 : (1500000 * H / 2 ^ m) ^ 2 = 4 * (750000 * H / 2 ^ m) ^ 2 := by ring
  rw [level, h5]
  linarith [sq_nonneg (750000 * H / 2 ^ m)]

/-- A Laplace window has a bounded size. -/
theorem level_wave (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ B : ℝ, 0 < B ∧ ∀ (p : Window) (b : ℕ), IsSource p (2 ^ b / 1000) →
      level i j ν p (wave b) ≤ B ^ 2 := by
  obtain ⟨K, hK, hw⟩ := Triangle.exists_wave_bound h hij
  have hC := curvature_nonneg bump
  refine ⟨36000000 * curvature bump + K + 1, by positivity, fun p b hp => ?_⟩
  have hr : 2 ^ b / 1000 ≤ 2 ^ (b + 2) :=
    (Nat.div_le_self _ _).trans (Nat.pow_le_pow_right two_pos (by omega))
  have h1 := defect_box h hij hp hr (div_nonneg (mul_nonneg (by norm_num) hC) (by positivity))
    (wave_support b) (abs_wave_le b)
  have e : 750000 * (3 * curvature bump / 4 ^ b) * 4 ^ (b + 2) = 36000000 * curvature bump := by
    rw [pow_add]; field_simp; ring
  rw [e] at h1
  have h2 := sq_le_sq' (by linarith [(abs_le.mp (hw p b hp)).1]) (abs_le.mp (hw p b hp)).2
  rw [level]
  nlinarith [mul_nonneg hC hK]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle
end
