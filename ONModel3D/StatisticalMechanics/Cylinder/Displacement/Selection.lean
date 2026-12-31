module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Local

/-! Cut selection using the local count in the threshold average.
The noise is sampled and truncated on the entire torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open MeasureTheory High Cylinder.Cuts
open Stiffness.Cut.Random

variable {L b d : ℕ+} {r a z X l t : ℝ}
  {A B : Finset (Torus L b d)} {i j : Torus L b d}
  {ξ : Torus L b d → ℝ} {W : Finset (Torus L b d) → ℝ}

theorem Confined.height (hc : Confined l A) (hl : 2 ≤ l) (ht : a ≤ l/8)
    (hs : r^2 ≤ a/8) (hW : Monotone W)
    (hX : 0 < X) (hWX : ∀ S, 0 ≤ W S ∧ W S ≤ X) (hr : 0 < r) (ha : 0 < a) :
    ∃ z ∈ Set.Ioc (a/4) (a/2),
      (a/4) * count A r z ≤ 24 * r^2 * l^3 ∧
      (a/4) * variation A W r z ≤ 64 * r * Real.exp 24 * X := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (a/4) (a/2))
  have hz : a/4 ≤ a/2 := by linarith
  have hμ : μ.real Set.univ = a/4 := by
    simp only [μ, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal
      (sub_nonneg.mpr hz)]
    ring
  have hm : ∀ᵐ z ∂μ, z ∈ Set.Ioc (a/4) (a/2) := ae_restrict_mem measurableSet_Ioc
  obtain ⟨hi, hu⟩ := variation_bound A hW hWX hr hz
  obtain ⟨z, hz', hc', hv⟩ := select_both hm hμ (by positivity)
    (by positivity) (by positivity) (integrable_count A r _ _) hi
    (count_nonneg A r) (variation_nonneg A hW hr.le) (hc.integral_count hl ht ha hs) hu
  exact ⟨z, hz', by linarith only [hc'], by linarith only [hv]⟩

theorem Confined.point (hc : Confined l A) (hl : 2 ≤ l) (ht : a ≤ l/8)
    (hs : r^2 ≤ a/8) (hW : Monotone W)
    (hX : 0 < X) (hWX : ∀ S, 0 ≤ W S ∧ W S ≤ X) (hr₀ : 1 ≤ r) (ha : 0 < a)
    (htrunc : 8 * (Fintype.card (Torus L b d) : ℝ) ≤ Real.exp (r / 2)) :
    ∃ z ∈ Set.Ioc (a/4) (a/2), ∃ ξ : Torus L b d → ℝ,
      (∀ i, |ξ i| ≤ r^2) ∧
      (a/4) * ((strip r (cut A z ξ)).card : ℝ) ≤ 24 * r^2 * l^3 ∧
      (a/4) * (∑ j, jump A W r z ξ j) ≤ 256 * r * Real.exp 24 * X := by
  have hr : 0 < r := zero_lt_one.trans_le hr₀
  obtain ⟨z, hz, hc', hv⟩ := hc.height hl ht hs hW hX hWX hr ha
  let g (ξ : Torus L b d → ℝ) := (a/4) * ∑ j, jump A W r z ξ j
  have hg : Integrable g (noise (fun _ => r)) :=
    (integrable_finsetSum _ fun j _ => integrable_jump A hWX hr z j).const_mul _
  have hn (ξ) : 0 ≤ g ξ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => jump_nonneg hW hr.le j)
  have he : (∫ ξ, g ξ ∂noise (fun _ => r)) ≤ 64 * r * Real.exp 24 * X := by
    unfold g
    rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_jump A hWX hr z j]
    exact hv
  obtain ⟨ξ, hξ, hξ'⟩ := select_noise hr htrunc (by positivity) hg hn he
  refine ⟨z, hz, ξ, hξ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (strip_le hr₀ hξ) (by positivity)).trans hc'
  · unfold g at hξ'
    linarith only [hξ']

theorem local_section (ha : 0 < a) (hl : 2 ≤ l) (ht : a*l ≤ l/8) (hr : 1 ≤ r)
    (hs : r ^ 2 ≤ a*l/8) (he : 8 * (Fintype.card (Torus L b d):ℝ) ≤ Real.exp (r/2))
    (hk : Cylinder.Cuts.constant ≤ a^2 * r^31) :
    SectionAt L b d l (a*l) r := by
  intro A B hc hAB W hW X hX hWX
  have hL : 0 < l := by linarith only [hl]
  have har := mul_pos ha hL
  rcases hX.eq_or_lt with hX | hX
  · have hzero (S) : W S = 0 := le_antisymm ((hWX S).2.trans_eq hX.symm) (hWX S).1
    have hz : a * l / 2 ∈ Set.Ioc (a * l / 4) (a * l / 2) :=
      ⟨by linarith only [har], le_rfl⟩
    have hp := apart_cut (ξ := 0) hAB hz hs fun i => by simp [sq_nonneg r]
    exact ⟨_, hp.1, hp.2, by simp [bill, hzero, ← hX]⟩
  obtain ⟨z, hz, ξ, hξ, hv, hj⟩ := hc.point hl ht hs hW hX hWX hr har he
  have hp := apart_cut hAB hz hs hξ
  refine ⟨_, hp.1, hp.2, Cylinder.Cuts.bound ha hL (zero_lt_one.trans_le hr) hX.le
    (Finset.sum_nonneg fun j _ => jump_nonneg hW (zero_le_one.trans hr) j)
    (bill_sq hW hr hξ) ?_ hj hk⟩
  exact hv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
