module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Dilation

/-! A dilation is an integer power of a dilation arbitrarily close
to one. At each intermediate mesh the eventual positivity assumption
permits cancellation in the product of successive ratios. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Filter
open Scaling.Dilation (mesh tendsto_mesh)
open scoped Topology

private theorem ratio_pow {b : Spacing → ℝ} (hb : ∀ᶠ a in atBot, 0 < b a)
    {r : Spacing} {q : ℝ} (h : Tendsto (fun a => b (mesh r a) / b a) atBot (𝓝 q))
    (n : ℕ) :
    Tendsto (fun a => b (mesh ⟨r.val ^ n, pow_pos r.property n⟩ a) / b a) atBot (𝓝 (q ^ n)) := by
  induction n with
  | zero =>
    rw [pow_zero q]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hb] with a ha
    simp only [mesh, pow_zero, one_mul, Subtype.coe_eta, div_self ha.ne']
  | succ n ih =>
    let s : Spacing := ⟨r.val ^ n, pow_pos r.property n⟩
    rw [pow_succ' q]
    refine ((h.comp (tendsto_mesh s)).mul ih).congr' ?_
    filter_upwards [(tendsto_mesh s).eventually hb] with a ha
    change b (mesh r (mesh s a)) / b (mesh s a) * (b (mesh s a) / b a) = _
    rw [div_mul_div_cancel₀ ha.ne']
    simp only [mesh, s, pow_succ', mul_assoc]

theorem ratio_extend {b : Spacing → ℝ} (hb : ∀ᶠ a in atBot, 0 < b a)
    (h : ∀ᶠ r in 𝓝 (⟨1, one_pos⟩ : Spacing), ∃ q : ℝ, 0 < q ∧
      Tendsto (fun a => b (mesh r a) / b a) atBot (𝓝 q)) (r : Spacing) :
    ∃ q : ℝ, 0 < q ∧ Tendsto (fun a => b (mesh r a) / b a) atBot (𝓝 q) := by
  let root (n : ℕ) : Spacing := ⟨Real.exp (Real.log r.val / n), Real.exp_pos _⟩
  have ht : Tendsto root atTop (𝓝 (⟨1, one_pos⟩ : Spacing)) := by
    refine tendsto_subtype_rng.mpr ?_
    have hl := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.log r.val)
    simpa only [root, div_eq_mul_inv, mul_zero, Real.exp_zero, Function.comp_def] using
      (Real.continuous_exp.tendsto _).comp hl
  obtain ⟨n, hn, q, hq, htq⟩ := ((eventually_gt_atTop 0).and (ht.eventually h)).exists
  have he : (⟨(root n).val ^ n, pow_pos (root n).property n⟩ : Spacing) = r := by
    apply Subtype.ext
    change Real.exp (Real.log r.val / n) ^ n = r.val
    rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ (by positivity), Real.exp_log r.property]
  refine ⟨q ^ n, pow_pos hq n, ?_⟩
  simpa only [he] using ratio_pow hb htq n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
