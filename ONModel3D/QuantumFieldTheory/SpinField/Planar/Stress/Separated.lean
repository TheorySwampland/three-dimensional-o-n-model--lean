module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word

/-!
# Constant normalization preserves separated limits

The two expansions use identical component words. Their scalar coefficients
have the same limit slot by slot. Uniform boundedness of each original
difference controls the whole error, without any rate of convergence.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ} {z : Spacing → Spacing}
    {D : Calibration} {K : Correlations} {a : ℕ → Spacing} {l : Part → ℝ}

/-- Changing the calibration factors contributes a vanishing uniform error
to every list of finite differences of an allowed word. -/
theorem tendsto_differences_word_change
    (ha : Vanishing a) (hp : ∀ c n, 0 < D.factor c n) (hl : ∀ c, 0 < l c)
    (hc : ∀ c, Tendsto (D.factor c) atTop (𝓝 (l c)))
    (hK : ∀ n u, ContDiffOn ℝ ∞ (K n u) {x | Function.Injective x})
    (h : Separated ν Δ B z D K a)
    {n : ℕ} {s : Fin n → Slot} (hs : ∀ i, Allowed D a (s i))
    (I : List (Fin n × Fin 3)) {L : Set (Config 2 n)}
    (hL : IsCompact L) (hi : ∀ y ∈ L, Function.Injective y) :
    Tendsto (fun p : ℕ × (Fin n → Site) =>
      differences (a p.1) I (word ν Δ B z (constantNormalization D l) (a p.1) p.1 s) p.2 -
        differences (a p.1) I (word ν Δ B z D (a p.1) p.1 s) p.2)
      (meshFilter a L) (𝓝 0) := by
  let t := fun (b : Fin n → Bool) i => slotPart (s i) (b i)
  let r := fun (b : Fin n → Bool) k =>
    (∏ i, slotRatio D l (a k) k (s i) (b i)) - ∏ i, slotWeight (s i) (b i)
  have ht : ∀ b i, Allowed D a (t b i) :=
    fun b i => allowed_slotPart (hs i) (b i)
  have hr : ∀ b, Tendsto (r b) atTop (𝓝 0) := by
    intro b
    exact tendsto_sub_nhds_zero_iff.mpr
      (tendsto_finsetProd Finset.univ fun i _ => tendsto_slotRatio hl hc ha (hs i) (b i))
  refine (tendsto_meshCombination hK h t ht r hr I hL hi).congr ?_
  rintro ⟨k, x⟩
  rw [differences_word_change ν Δ B z hp hs, differences_word_split ν Δ B z hs]
  simp only [t, r, sub_mul, Finset.sum_sub_distrib]

/-- Constant normalization preserves all separated limits on the given
mesh, with the same continuum kernel and the same local probe coefficients. -/
theorem separated_constantNormalization
    (ha : Vanishing a) (hp : ∀ c n, 0 < D.factor c n) (hl : ∀ c, 0 < l c)
    (hc : ∀ c, Tendsto (D.factor c) atTop (𝓝 (l c)))
    (hK : ∀ n u, ContDiffOn ℝ ∞ (K n u) {x | Function.Injective x})
    (h : Separated ν Δ B z D K a) :
    Separated ν Δ B z (constantNormalization D l) K a := by
  intro n s had I L hL hi ε hε
  have hs : ∀ i, Allowed D a (s i) := fun i => allowed_constantNormalization.mp (had i)
  have hm := (tendsto_differences_word_change ha hp hl hc hK h hs I hL hi).add
    (tendsto_meshError h hs I hL hi)
  simpa only [coefficient_constantNormalization, Real.dist_eq, sub_add_sub_cancel, add_zero,
    sub_zero] using eventually_meshFilter.mp (Metric.tendsto_nhds.mp hm ε hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
