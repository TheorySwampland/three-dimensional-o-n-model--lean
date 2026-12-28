module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Branch
import Mathlib.Tactic.Linarith

/-! Stability of the magnetic channel upon removing the exceptional
flag. The densities against the four fair answers lie in [1/2, 3/2], so
the entropy change can be charged directly to the bad probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory Set

private theorem log_ratio {a b : ℝ} (ha : a ∈ Icc (1/2) (3/2)) (hb : b ∈ Icc (1/2) (3/2)) :
    Real.log a - Real.log b ≤ 2 ∧ Real.exp (Real.log a - Real.log b) ≤ 3 := by
  have h : 0 < a := by linarith [ha.1]
  have k : 0 < b := by linarith [hb.1]
  rw [← Real.log_div h.ne' k.ne', Real.exp_log (div_pos h k)]
  have ht : a / b ≤ 3 := (div_le_iff₀ k).mpr (by linarith [ha.2,hb.1])
  exact ⟨(Real.log_le_sub_one_of_pos (div_pos h k)).trans (by linarith), ht⟩

private theorem delta_lip {a b c d x y : ℝ}
    (ha : a ∈ Icc (1/2) (3/2)) (hb : b ∈ Icc (1/2) (3/2))
    (hc : c ∈ Icc (1/2) (3/2)) (hd : d ∈ Icc (1/2) (3/2))
    (hx : |a - c| ≤ x) (hy : |b - d| ≤ y) :
    delta a b ≤ delta c d + 2 * (x + y) := by
  let u := Real.log a - Real.log b
  have hu : |u| ≤ 2 := abs_le.mpr ⟨by unfold u; linarith only [(log_ratio hb ha).1],
    (log_ratio ha hb).1⟩
  have hv : |1 - Real.exp u| ≤ 2 := by
    unfold u
    rw [abs_le]
    constructor <;> linarith only [(log_ratio ha hb).2, Real.exp_pos (Real.log a - Real.log b)]
  have h₁ : (a - c) * u ≤ x * 2 :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul hx hu (abs_nonneg _) ((abs_nonneg _).trans hx)))
  have h₂ : (b - d) * (1 - Real.exp u) ≤ y * 2 :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul hy hv (abs_nonneg _) ((abs_nonneg _).trans hy)))
  have h₃ : test a b u = delta a b :=
    test_eq (by linarith [ha.1]) (by linarith [hb.1])
  have h₄ := test_le (show 0 < c by linarith [hc.1]) (show 0 < d by linarith [hd.1]) u
  unfold test at h₃ h₄
  linarith only [h₁, h₂, h₃, h₄]

namespace Prior

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ρ : Measure Z} [IsFiniteMeasure ρ] {G : Set Z} (p q : Prior ρ)
    {m : Z → Fin 2 → ℝ}

private theorem mean_diff (hm : ∀ i, Continuous fun z => m z i)
    (hu : ∀ z i, |m z i| ≤ 1 / 4) (hG : MeasurableSet G)
    (h : ρ G ≠ 0) (i : Fin 2) :
    |(p.given h).mean m i - p.mean m i| ≤ p.share Gᶜ / 2 := by
  have hi : Integrable (fun z => p.d z * m z i) ρ :=
    (p.cont.mul (hm i)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : p.mean m i =
      p.share G * (p.given h).mean m i + ∫ z in Gᶜ, p.d z * m z i ∂ρ := by
    have h' := p.out_scale m i h
    change (∫ z, p.d z * m z i ∂ρ) = _
    rw [← integral_add_compl hG hi, h']
    rfl
  have hb : |∫ z in Gᶜ, p.d z * m z i ∂ρ| ≤ p.share Gᶜ * (1 / 4) := by
    apply abs_integral_le_integral_abs.trans
    rw [share, ← integral_mul_const]
    apply integral_mono hi.restrict.abs (p.integrable.restrict.mul_const _)
    intro z
    simp only [abs_mul, abs_of_pos (p.pos z)]
    exact mul_le_mul_of_nonneg_left (hu z i) (p.pos z).le
  have hg : |p.share Gᶜ * (p.given h).mean m i| ≤ p.share Gᶜ * (1 / 4) := by
    rw [abs_mul, abs_of_nonneg (p.share_mem _).1]
    exact mul_le_mul_of_nonneg_left ((p.given h).mean_bound hm hu i) (p.share_mem _).1
  rw [he, show p.share G = 1 - p.share Gᶜ by linarith only [p.share_add hG]]
  rw [abs_le] at hb hg ⊢
  constructor <;> linarith only [hb.1, hb.2, hg.1, hg.2]

private theorem trial_diff (hm : ∀ i, Continuous fun z => m z i)
    (hu : ∀ z i, |m z i| ≤ 1 / 4) (hG : MeasurableSet G)
    (h : ρ G ≠ 0) (y : Relay.Bit) :
    |Relay.law ((p.given h).mean m) y - Relay.law (p.mean m) y| ≤ p.share Gᶜ := by
  have ht (i : Fin 2) :
      |Relay.answer y i * ((p.given h).mean m i - p.mean m i)| ≤ p.share Gᶜ / 2 := by
    rw [abs_mul, Relay.abs_answer, one_mul]
    exact p.mean_diff hm hu hG h i
  rw [Relay.law, Relay.law, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, Fin.sum_univ_two]
  exact (abs_add_le _ _).trans ((add_le_add (ht 0) (ht 1)).trans_eq (add_halves _))

/-- Erasing the exceptional flag from the two trial answers costs at
most a fixed multiple of the bad probabilities under the two priors. -/
theorem trial_cost (hm : ∀ i, Continuous fun z => m z i)
    (hu : ∀ z i, |m z i| ≤ 1 / 4) (hG : MeasurableSet G) (h : ρ G ≠ 0) :
    p.share G * bitCost ((p.given h).mean m) ((q.given h).mean m) ≤
      bitCost (p.mean m) (q.mean m) + 2 * (p.share Gᶜ + q.share Gᶜ) := by
  apply (mul_le_of_le_one_left
    (bitCost_nonneg ((p.given h).mean_bound hm hu) ((q.given h).mean_bound hm hu))
      (p.share_mem G).2).trans
  have hv (y : Relay.Bit) := delta_lip (Relay.law_bound ((p.given h).mean_bound hm hu) y)
    (Relay.law_bound ((q.given h).mean_bound hm hu) y)
    (Relay.law_bound (p.mean_bound hm hu) y) (Relay.law_bound (q.mean_bound hm hu) y)
    (p.trial_diff hm hu hG h y) (q.trial_diff hm hu hG h y)
  have ha := Finset.sum_le_sum (s := Finset.univ) fun y _ => hv y
  rw [Finset.sum_add_distrib, Relay.sum_bit (fun _ => 2 * (p.share Gᶜ + q.share Gᶜ))] at ha
  unfold bitCost
  linarith only [ha]

end Prior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
