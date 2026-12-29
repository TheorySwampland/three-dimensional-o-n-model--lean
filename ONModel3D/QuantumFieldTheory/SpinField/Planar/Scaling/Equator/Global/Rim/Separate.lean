module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Separate.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Master
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! # Uniform planar separation after arbitrary previous readings

Only one of the two sets needs a diameter bound and space inside
the box. The price is quadratic in diameter divided by gap. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Separate

open UniqueCFT.Entropy UniqueCFT.Entropy.Partition
open Plane (place layer record)

/-- The gap can be a small fraction of the diameter scale. -/
theorem strong {q : ℝ} (hq : 0 < q) :
    ∃ D C : ℝ, 0 ≤ D ∧ 0 ≤ C ∧ ∀ (n : ℕ) (R s : ℝ), D ≤ s → s ≤ R →
    ∀ A B Y : Finset Sweep.Site, A ⊆ layer n → B ⊆ layer n → Y ⊆ layer n →
      Disjoint A B → Disjoint A Y → Disjoint B Y →
      (∀ x ∈ A, ∀ y ∈ A, ∀ i, |(x i : ℝ) - y i| ≤ 1000*R) →
      (∀ x ∈ A, ∀ y ∈ B, ∃ i, q*s ≤ |(x i : ℝ) - y i|) →
      (∀ x ∈ A, ∀ i, |(x i : ℝ)| + 1000*R ≤ n) →
      info (record n) Y A B ≤ C*(R/s)^2 := by
  obtain ⟨c, hc, hblock⟩ := Prior.Sheet.bound 2 1
  obtain ⟨K, hK, hamp⟩ := Prior.amplitude_bound
  let t := min 1 (q/200)
  have ht : 0 < t := by unfold t; positivity
  let U := 41*(2*(1000/t+120)+5)^2
  have hu : 0 ≤ U := by unfold U; positivity
  let C := U*c + 3 * (K * (1 + U*c + U*c))
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨1/t, C, by positivity, hC, ?_⟩
  intro n R s hs hR A B Y ha hb hy _ hay hby hdiam hsep hedge
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [info]
    positivity
  have hs' : 0 < s := lt_of_lt_of_le (by positivity : 0 < 1/t) hs
  have hR' := hs'.trans_le hR
  have hl : 1 ≤ t*s := by rw [mul_comm]; exact (div_le_iff₀ ht).mp hs
  have hl' : t*s ≤ R := (mul_le_of_le_one_left hs'.le (min_le_left _ _)).trans hR
  obtain ⟨k, hk, hcard⟩ := scale ht hs' hR
  obtain ⟨a, ha'⟩ := id hne
  have hroom : ∀ x ∈ A, ‖place x‖ + 140*(t*s) ≤ n ∧
      ‖place x - place a‖ + 120*(t*s) ≤ k*(t*s) := by
    intro x hx
    have h : ‖place x‖ ≤ (n : ℝ) - 1000*R := by
      refine (pi_norm_le_iff_of_nonneg (by linarith only [hedge x hx 0, abs_nonneg (x 0 : ℝ)])).mpr fun i => ?_
      rw [Int.norm_eq_abs]
      fin_cases i
      · change |((0 : ℤ) : ℝ)| ≤ _
        rw [Int.cast_zero, abs_zero]
        linarith only [hedge x hx 0, abs_nonneg (x 0 : ℝ)]
      · exact (le_sub_iff_add_le).mpr (hedge x hx 0)
      · exact (le_sub_iff_add_le).mpr (hedge x hx 1)
    have h' : ‖place x - place a‖ ≤ 1000*R := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      rw [Pi.sub_apply, Int.norm_eq_abs, Int.cast_sub]
      fin_cases i
      · change |((0 : ℤ) : ℝ) - ((0 : ℤ) : ℝ)| ≤ _
        rw [sub_self, abs_zero]
        positivity
      · exact hdiam x hx a ha' 0
      · exact hdiam x hx a ha' 1
    exact ⟨by linarith only [hl', h, hR'], (add_le_add h' le_rfl).trans hk⟩
  have hfar : ∀ y ∈ B, 128*(t*s) ≤ radius A y := by
    intro y hy'
    obtain ⟨x, hx, he⟩ := Arm.Opening.Guard.depth_attained (p := y 0) (q := y 1) hne
    rw [radius, he, abs_sub_comm (y 0 : ℝ), abs_sub_comm (y 1 : ℝ)]
    have ht' : 128*(t*s) ≤ q*s := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by
        linarith only [ht, show t ≤ q/200 from min_le_right _ _]) hs'.le
    obtain ⟨i, hi⟩ := hsep x hx y hy'
    fin_cases i
    · exact (ht'.trans hi).trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact (ht'.trans hi).trans (le_add_of_nonneg_left (abs_nonneg _))
  have h := charge (a := place a) rfl (hblock n) hc hl hy (Finset.subset_sdiff.mpr ⟨ha, hay⟩)
    (Finset.subset_sdiff.mpr ⟨hb, hby⟩) hne hroom hfar hK (hamp n)
  exact h.trans (expense hc hK hcard ((one_le_div hs').mpr hR))

/-- At comparable scales, the cost is uniform. -/
theorem bound {q : ℝ} (hq : 0 < q) :
    ∃ D C : ℝ, 0 ≤ D ∧ 0 ≤ C ∧ ∀ (n : ℕ) (s : ℝ), D ≤ s →
    ∀ A B Y : Finset Sweep.Site, A ⊆ layer n → B ⊆ layer n → Y ⊆ layer n →
      Disjoint A B → Disjoint A Y → Disjoint B Y →
      (∀ x ∈ A, ∀ y ∈ A, ∀ i, |(x i : ℝ) - y i| ≤ 1000*s) →
      (∀ x ∈ A, ∀ y ∈ B, ∃ i, q*s ≤ |(x i : ℝ) - y i|) →
      (∀ x ∈ A, ∀ i, |(x i : ℝ)| + 1000*s ≤ n) →
      info (record n) Y A B ≤ C := by
  obtain ⟨D, C, hD, hC, h⟩ := strong hq
  refine ⟨max D 1, C, hD.trans (le_max_left _ _), hC, ?_⟩
  intro n s hs A B Y ha hb hy hab hay hby hd hg he
  have hp := zero_lt_one.trans_le ((le_max_right _ _).trans hs)
  simpa only [div_self hp.ne', one_pow, mul_one] using
    h n s s ((le_max_left _ _).trans hs) le_rfl A B Y ha hb hy hab hay hby hd hg he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Separate
end
