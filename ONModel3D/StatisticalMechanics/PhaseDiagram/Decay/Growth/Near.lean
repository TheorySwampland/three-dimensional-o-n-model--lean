module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Axis
import MaximalCorrelation.Basis

/-! Comparison of the charges in a neighbourhood of an axis point,
large-charge/endpointspread.md (7), first formula. The steps along a coordinate
and two face-diagonal normals are summed on a short path. The constants depend
only on the ratio of the axial values at the two scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal exists_good_path)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {k : ℕ}
  {b : ℕ} {A : ℝ} {x w : Site}

private theorem charge_edge (h : BoundaryState β ν) (hij : i ≠ j) (hk : k ≠ 0) (hA : 0 ≤ A)
    (hM : ∀ y : Site, (b : ℝ) ≤ dist y 0 → charge i j k ν y ≤ A)
    (n : Normal) (hx : 4 * (b : ℝ) + 10 * dist w 0 ≤ |(n.ht x : ℝ)|)
    {u v : Site} (hu : dist u 0 ≤ 5 * dist w 0) (hv : dist v 0 ≤ 5 * dist w 0)
    (he : v = u + n.v) :
    |charge i j k ν (x + v) - charge i j k ν (x + u)| ≤ A / ((b : ℝ) + 1) := by
  rcases le_total 0 (n.ht x : ℝ) with hp | hp
  · rw [abs_of_nonneg hp] at hx
    have hu' : 4 * (b : ℤ) ≤ n.ht (x + u) := by
      rw [map_add]
      exact_mod_cast (show 4 * (b : ℝ) ≤ (n.ht x : ℝ) + n.ht u by
        linarith [(abs_le.mp (n.bound u)).1])
    rw [he, ← add_assoc]
    exact charge_step h hij hk hA hM n hu'
  · rw [abs_of_nonpos hp] at hx
    have hv' : 4 * (b : ℤ) ≤ n.ht (-(x + v)) := by
      rw [map_neg, map_add]
      exact_mod_cast (show 4 * (b : ℝ) ≤ -((n.ht x : ℝ) + n.ht v) by
        linarith [(abs_le.mp (n.bound v)).2])
    have hs := charge_step h hij hk hA hM n hv'
    rwa [show -(x + v) + n.v = -(x + u) by rw [he]; abel, charge_neg h.stationary,
      charge_neg h.stationary, abs_sub_comm] at hs

theorem charge_displacement (h : BoundaryState β ν) (hij : i ≠ j) (hk : k ≠ 0) (hA : 0 ≤ A)
    (hM : ∀ y : Site, (b : ℝ) ≤ dist y 0 → charge i j k ν y ≤ A)
    (hx : 4 * (b : ℝ) + 10 * dist w 0 ≤ dist x 0) :
    |charge i j k ν (x + w) - charge i j k ν x| ≤ 5 * dist w 0 * (A / ((b : ℝ) + 1)) := by
  obtain ⟨p, m, h0, hw, hl, he, hd⟩ := exists_good_path x w
  let f (a : ℕ) := charge i j k ν (x + p a)
  have hs (a : ℕ) (ha : a < m) : |f (a + 1) - f a| ≤ A / ((b : ℝ) + 1) := by
    obtain ⟨n, hn, hv⟩ := he a ha
    rcases hv with hv | hv
    · exact charge_edge h hij hk hA hM n (hx.trans hn) (hd a ha.le) (hd (a + 1) ha) hv
    · rw [abs_sub_comm]
      exact charge_edge h hij hk hA hM n (hx.trans hn) (hd (a + 1) ha) (hd a ha.le)
        (by rw [hv, sub_add_cancel])
  have ht := Finset.abs_sum_le_sum_abs (fun a => f (a + 1) - f a) (Finset.range m)
  rw [Finset.sum_range_sub] at ht
  have hsum := ht.trans (Finset.sum_le_card_nsmul _ _ _ fun a ha => hs a (Finset.mem_range.mp ha))
  rw [Finset.card_range, nsmul_eq_mul] at hsum
  have hf := hsum.trans (mul_le_mul_of_nonneg_right hl (by positivity))
  simpa only [f, h0, hw, add_zero] using hf

/-- Near an axis point the charge keeps half of its axial value. The size of the
neighbourhood depends only on the ratio of the two axial values. -/
theorem charge_near (c : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ {N : ℕ+} {β : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {k : ℕ},
    BoundaryState β ν → i ≠ j → k ≠ 0 → ∀ (r : ℕ) (w : Site), 1 ≤ r →
      charge i j k ν (axis (r / 16)) ≤ c * charge i j k ν (axis r) → (radius w : ℝ) ≤ ε * r →
        charge i j k ν (axis r) / 2 ≤ charge i j k ν (axis r + w) := by
  have hc0 : 0 < |c| + 1 := by positivity
  refine ⟨1 / (160 * (|c| + 1)), by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    linarith [abs_nonneg c]
  intro N β ν i j k h hij hk r w hr hc hw
  let g (s : ℕ) := charge i j k ν (axis s)
  have hg (s : ℕ) : 0 < g s := charge_axis_pos h hij hk s
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [radius_cast, ← dist_zero_right] at hw
  have hw' : 160 * (|c| + 1) * dist w 0 ≤ r := by
    rwa [one_div, inv_mul_eq_div, le_div_iff₀' (by positivity)] at hw
  have hb : 4 * ((r / 16 : ℕ) : ℝ) ≤ r / 4 := by
    have : ((r / 16 : ℕ) : ℝ) ≤ r / 16 := Nat.cast_div_le
    linarith
  have hb' : (r : ℝ) / 16 ≤ ((r / 16 : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show r ≤ (r / 16 + 1) * 16 by omega)
  have hd : dist (axis r) 0 = r := by rw [dist_zero_right, ← radius_cast, radius_axis]
  have ht := charge_displacement (b := r / 16) (A := g (r / 16)) (x := axis r) (w := w) h hij hk
    (hg _).le (fun y hy => (charge_le_axis h hij hk y).trans (charge_anti h hij hk (by
      rw [dist_zero_right, ← radius_cast] at hy
      exact_mod_cast hy))) (by
      rw [hd]
      nlinarith [abs_nonneg c, dist_nonneg (x := w) (y := 0)])
  have he : 5 * dist w 0 * (g (r / 16) / (((r / 16 : ℕ) : ℝ) + 1)) ≤ g r / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hc' : g (r / 16) ≤ (|c| + 1) * g r := hc.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one)) (hg r).le)
    calc 5 * dist w 0 * g (r / 16) ≤ 5 * dist w 0 * ((|c| + 1) * g r) := by gcongr
      _ = 160 * (|c| + 1) * dist w 0 * (g r / 32) := by ring
      _ ≤ r * (g r / 32) := mul_le_mul_of_nonneg_right hw' (by linarith [hg r])
      _ = g r / 2 * (r / 16) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb' (by linarith [hg r])
  have := (abs_le.mp (ht.trans he)).1
  change g r / 2 ≤ _
  change -(g r / 2) ≤ _ - g r at this
  linarith

theorem axial_near (c : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ {N : ℕ+} {β : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}, BoundaryState β ν → i ≠ j →
    ∀ (r : ℕ) (w : Site), 1 ≤ r → axial i j ν (r / 16) ≤ c * axial i j ν r →
      (radius w : ℝ) ≤ ε * r → axial i j ν r / 2 ≤ charge i j 1 ν (axis r + w) := by
  obtain ⟨ε, he, -, hn⟩ := charge_near c
  exact ⟨ε, he, fun h hij => hn h hij one_ne_zero⟩

/-- The neighbourhood of the axis point fills a part of the box. -/
theorem near_box (c : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ {N : ℕ+} {β : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}, BoundaryState β ν → i ≠ j →
    ∀ r : ℕ, 1 ≤ r → axial i j ν (r / 16) ≤ c * axial i j ν r →
      δ * r ^ 3 * axial i j ν r ≤ ∑ x ∈ box (2 * r), charge i j 1 ν x := by
  obtain ⟨ε, he, he1, hn⟩ := charge_near c
  refine ⟨ε ^ 3 / 2, by positivity, fun {N β ν i j} h hij r hr hc => ?_⟩
  let m := ⌊ε * r⌋₊
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hm : (m : ℝ) ≤ ε * r := Nat.floor_le (by positivity)
  have hmr : m ≤ r := by
    have := hm.trans (mul_le_of_le_one_left hr0 he1)
    exact_mod_cast this
  have hs : ∑ w ∈ box m, charge i j 1 ν (axis r + w) ≤ ∑ x ∈ box (2 * r), charge i j 1 ν x := by
    rw [← Finset.sum_image (f := charge i j 1 ν) (g := fun w => axis r + w)
      fun _ _ _ _ hw => add_left_cancel hw]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_)
      fun y _ _ => charge_nonneg h hij 1 y
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    refine radius_le.mp ((radius_add _ _).trans ?_)
    have := radius_le.mpr hw
    rw [radius_axis]
    omega
  refine le_trans ?_ ((Finset.card_nsmul_le_sum (box m) _ (axial i j ν r / 2) fun w hw =>
    hn h hij one_ne_zero r w hr hc ((Nat.cast_le.mpr (radius_le.mpr hw)).trans hm)).trans hs)
  have hu : ε * r ≤ 2 * (m : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (ε * r)
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hg := (axial_pos h hij r).le
  rw [nsmul_eq_mul, Pressure.box_card]
  push_cast
  calc ε ^ 3 / 2 * r ^ 3 * axial i j ν r = (ε * r) ^ 3 * (axial i j ν r / 2) := by ring
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
