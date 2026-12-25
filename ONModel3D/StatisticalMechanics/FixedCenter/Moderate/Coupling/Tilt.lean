module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Cube
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Weight

/-! The comparison of two opposite tilts of one symmetric weight of the shares, and its
average over the spins. The entropies of the conditional laws are bounded by the
entropy of the whole law, critical-state/work/moderate.md, section seven, item 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling

open MeasureTheory Finset
open scoped unitInterval

variable {V : Type} [Fintype V]

/-- The factor between two shares which is paid by entropy. -/
def factor (D δ : ℝ) : ℝ := root (Real.exp (2 * |D|)) (δ / 2) ^ 2

theorem one_le_factor (D : ℝ) {δ : ℝ} (hδ : 0 < δ) : 1 ≤ factor D δ := by
  have h1 : 1 ≤ Real.exp (2 * |D|) := Real.one_le_exp (by positivity)
  have h2 : 1 ≤ Real.exp (1 + 1 / (δ / 2)) := Real.one_le_exp (by positivity)
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) h2)

/-- Two opposite monotone tilts of a symmetric weight. -/
theorem compare_symmetric [DecidableEq V] {D δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    {w B Φ Ψ : (V → I) → ℝ} (cw : Continuous w) (cB : Continuous B) (cΦ : Continuous Φ)
    (cΨ : Continuous Ψ) (hw : ∀ s, 0 < w s) (hB : ∀ s, 0 < B s) (mB : Monotone B)
    (hs : ∀ s, w (complement s) = w s) (hl : ∀ s r, w s * w r ≤ w (s ⊓ r) * w (s ⊔ r))
    (hf : ∀ s i r, w (Function.update s i r) ≤ Real.exp (2 * |D|) * w s)
    (hc : ∀ x y : V → I, x ≤ y → Ψ y ≤ Φ x +
      L * (univ.filter fun i => factor D δ * (x i).val < (y i).val).card) :
    (∫ s, w s * (B s * Ψ s)) ≤ (∫ s, w s * (B (complement s) * Φ s)) +
      L * δ * ((∫ s, w s * (B s * Real.log (B s))) -
        (∫ s, w s * B s) * Real.log ((∫ s, w s * B s) / ∫ s, w s)) := by
  have cA : Continuous fun s => B (complement s) := cB.comp continuous_complement
  have hm := compare_cube (half_pos hδ) (Real.one_le_exp (by positivity)) hL
    (F := fun s => w s * B (complement s)) (G := fun s => w s * B s) cw (cw.mul cA) (cw.mul cB)
    cΦ cΨ hw (fun s => mul_pos (hw s) (hB _)) (fun s => mul_pos (hw s) (hB s)) (fun s r => by
      have h2 := mul_le_mul (mB (complement_anti (inf_le_left : s ⊓ r ≤ s)))
        (mB (le_sup_right : r ≤ s ⊔ r)) (hB _).le (hB _).le
      have h3 := mul_le_mul (hl s r) h2 (mul_pos (hB _) (hB _)).le (mul_pos (hw _) (hw _)).le
      linarith) hf hc
  have e1 : ∫ s, w s * B (complement s) = ∫ s, w s * B s := by
    rw [← integral_complement (f := fun s => w s * B s) (cw.mul cB)]
    simp only [hs]
  have cL : Continuous fun s => w s * (B s * Real.log (B s)) :=
    cw.mul (cB.mul (cB.log fun s => (hB s).ne'))
  have e2 : ∫ s, w s * (B (complement s) * Real.log (B (complement s))) =
      ∫ s, w s * (B s * Real.log (B s)) := by
    rw [← integral_complement cL]
    simp only [hs]
  have e3 (s x : V → I) : w s * B x * Real.log (w s * B x / w s) = w s * (B x * Real.log (B x)) := by
    rw [mul_div_cancel_left₀ _ (hw s).ne', mul_assoc]
  have hz : 0 < ∫ s, w s * B s := integral_cube_pos (cw.mul cB) fun s => mul_pos (hw s) (hB s)
  simp only [cubeEntropy, e3, e1, e2] at hm
  simp only [mul_assoc (w _)] at hm
  refine le_of_mul_le_mul_left ?_ hz
  linarith

/-- The average of the conditional entropies is at most the entropy of the average. -/
theorem integral_entropy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g e z w : Ω → ℝ} {K m Z : ℝ} (hK : 0 ≤ K) (hm : 0 < m) (hf : Integrable f μ)
    (hg : Integrable g μ) (he : Integrable e μ) (hz : Integrable z μ) (hw : Integrable w μ)
    (pz : ∀ x, 0 < z x) (pw : ∀ x, 0 < w x) (hZ : ∫ x, w x ∂μ = Z) (hmZ : ∫ x, z x ∂μ = m * Z)
    (h : ∀ x, f x ≤ g x + K * (e x - z x * Real.log (z x / w x))) :
    ∫ x, f x ∂μ ≤ (∫ x, g x ∂μ) + K * ((∫ x, e x ∂μ) - m * Z * Real.log m) := by
  have key (x : Ω) : f x ≤ g x + K * (e x - (z x * Real.log m + z x - m * w x)) :=
    (h x).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (tangent (pz x) (pw x) hm) _) hK) _)
  have i1 := (hz.mul_const (Real.log m)).add hz
  have i2 := i1.sub (hw.const_mul m)
  have i3 := (he.sub i2).const_mul K
  refine (integral_mono hf (hg.add i3) key).trans_eq ?_
  calc
    _ = (∫ x, g x ∂μ) + ∫ x, K * (e x - (z x * Real.log m + z x - m * w x)) ∂μ := integral_add hg i3
    _ = (∫ x, g x ∂μ) + K * ((∫ x, e x ∂μ) - ∫ x, (z x * Real.log m + z x - m * w x) ∂μ) := by
      rw [integral_const_mul]
      exact congrArg (fun r => (∫ x, g x ∂μ) + K * r) (integral_sub he i2)
    _ = (∫ x, g x ∂μ) + K * ((∫ x, e x ∂μ) - ((∫ x, z x ∂μ) * Real.log m + (∫ x, z x ∂μ) -
        m * ∫ x, w x ∂μ)) := by
      have h1 : ∫ x, (z x * Real.log m + z x - m * w x) ∂μ =
          (∫ x, (z x * Real.log m + z x) ∂μ) - ∫ x, m * w x ∂μ := integral_sub i1 (hw.const_mul m)
      have h2 : ∫ x, (z x * Real.log m + z x) ∂μ = (∫ x, z x * Real.log m ∂μ) + ∫ x, z x ∂μ :=
        integral_add (hz.mul_const _) hz
      rw [h1, h2, integral_mul_const, integral_const_mul]
    _ = _ := by
      rw [hZ, hmZ]
      ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling
end
