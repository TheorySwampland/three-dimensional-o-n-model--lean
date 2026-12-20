module

public import ONModel3D.StatisticalMechanics.Directional.Charge

/-! Compare posterior means for two exterior conditions using the
window likelihood ratio. See ising-ii/random.md, lines 112–114. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

open MeasureTheory

variable {N : ℕ+} {β : ℝ} (M : Channel N β) {S B : Finset Site}

theorem mean_independent (hs : S ⊆ B) (z : M.Record) (b : Boundary N)
    (σ τ : SpinConfiguration N) {F : SpinConfiguration N → ℝ} (hd : DependsOn F (S : Set Site)) :
    M.mean B z b σ F = M.mean B z b τ F := by
  refine M.mean_eq B z b fun η => hd fun i hi => ?_
  simp only [fillRegion, dite_eq_left (hs hi)]

theorem mean_le (hb : 0 ≤ β) (hs : S ⊆ B) (z : M.Record) (b b' : Boundary N)
    (σ τ : SpinConfiguration N) {F : SpinConfiguration N → ℝ}
    (hf : Continuous F) (hd : DependsOn F (S : Set Site)) (hp : ∀ x, 0 ≤ F x) :
    M.mean B z b σ F ≤ Real.exp (M.charge B S z) * M.mean B z b' τ F := by
  have hi (v : Boundary N) : Integrable (fun η =>
      M.reading B S z v (fillRegion S σ η) * F (fillRegion S σ η)) (reference N S) := by
    have hc : Continuous (M.reading B S z v) :=
      Continuous.uncurry_left v (M.reading_continuous B S z)
    exact ((hc.mul hf).comp (continuous_fill S σ)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [M.mean_independent hs z b' τ σ hd, M.mean_reading hs z b σ hf hd,
    M.mean_reading hs z b' σ hf hd, prior, prior, ← integral_const_mul]
  refine integral_mono (hi b) ((hi b').const_mul _) fun η => ?_
  have hl := M.log_reading (b := b) (b' := b') hb (Finset.Subset.refl B) hs z
    (fun _ _ _ hj hn => (hn hj).elim) (fillRegion S σ η)
  have h := Real.le_exp_of_log_le (sub_le_iff_le_add.mp (le_trans (le_abs_self _) hl))
  rw [Real.exp_add, Real.exp_log (M.reading_pos _ _ _ _ _)] at h
  exact (mul_le_mul_of_nonneg_right h (hp _)).trans_eq (mul_assoc _ _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
