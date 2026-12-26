module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Window

/-! Combining finitely many windows at the same point preserves unit
mass and concentration. The power of the sum expands over all choices
of labels, including labels used more than once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {k : ℕ} {x : Point 2} {μ : FieldLaw 2}

def meanWindow (f : Fin k → RealTest) : RealTest := (k : ℝ)⁻¹ • ∑ i, f i

private theorem meanWindow_support (f : Fin k → RealTest) :
    tsupport ⇑(meanWindow f) ⊆ ⋃ i, tsupport ⇑(f i) := by
  refine closure_minimal ?_ (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
  intro u hu
  change meanWindow f u ≠ 0 at hu
  rw [meanWindow, smul_apply, smul_eq_mul, sum_apply] at hu
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hu)
  exact Set.mem_iUnion.mpr ⟨i, subset_tsupport _ hi⟩

theorem concentrates_meanWindow (hk : 0 < k) {f : Fin k → ℕ → RealTest}
    (hf : ∀ i, Concentrates (f i) x) :
    Concentrates (fun j => meanWindow fun i => f i j) x := by
  constructor
  · intro j
    have hc : IsCompact (⋃ i, tsupport ⇑(f i j)) :=
      isCompact_iUnion fun i => ((hf i).1 j).1.isCompact
    refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) (meanWindow_support _), ?_, ?_⟩
    · intro y
      simp only [meanWindow, smul_apply, smul_eq_mul, sum_apply]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ((hf i).1 j).2.1 _)
    · simp only [meanWindow, smul_apply, smul_eq_mul, sum_apply, integral_const_mul]
      rw [integral_finsetSum _ (fun i _ => (f i j).integrable)]
      simp only [fun i => ((hf i).1 j).2.2, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne')
  · intro ε hε
    filter_upwards [eventually_all.mpr fun i => (hf i).2 ε hε] with j hj u hu
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (meanWindow_support _ hu)
    exact hj i u hi

theorem magnetic_sum (ω : Field 2) (f : Fin k → RealTest) :
    magnetic ω (∑ i, f i) = ∑ i, magnetic ω (f i) := by
  simp only [magnetic, componentTest, map_sum, Complex.ofReal_sum,
    Finset.mul_sum, Finset.sum_add_distrib]

theorem magnetic_smul_test (ω : Field 2) (t : ℝ) (f : RealTest) :
    magnetic ω (t • f) = (t : ℂ) * magnetic ω f := by
  simp only [magnetic, componentTest, map_smul, smul_eq_mul, Complex.ofReal_mul, mul_add]
  rw [mul_left_comm Complex.I]

/-- The two lists contribute the same scaling factor once per slot. -/
theorem moment_replicate_smul (μ : FieldLaw 2) (t : ℝ) (k : ℕ) (f g : RealTest) :
    moment μ (List.replicate k (t • f)) (List.replicate k (t • g)) =
      (t : ℂ) ^ (k + k) * moment μ (List.replicate k f) (List.replicate k g) := by
  rw [moment, moment, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [List.map_replicate, List.prod_replicate, magnetic_smul_test, mul_pow,
    map_mul, map_pow, Complex.conj_ofReal, pow_add]
  exact mul_mul_mul_comm _ _ _ _

private theorem expand_power (ω : Field 2) (f : Fin k → RealTest) :
    magnetic ω (∑ i, f i) ^ k =
      ∑ σ : Fin k → Fin k, ∏ i, magnetic ω (f (σ i)) := by
  rw [magnetic_sum, ← Fin.prod_const]
  exact Fintype.prod_sum (fun _ i : Fin k => magnetic ω (f i))

theorem moment_replicate_sum (hi : HasProducts μ) (f g : Fin k → RealTest) :
    moment μ (List.replicate k (∑ i, f i)) (List.replicate k (∑ i, g i)) =
      ∑ σ : Fin k → Fin k, ∑ τ : Fin k → Fin k,
        moment μ (List.ofFn (f ∘ σ)) (List.ofFn (g ∘ τ)) := by
  let W (σ τ : Fin k → Fin k) (ω : Field 2) :=
    (∏ i, magnetic ω (f (σ i))) * starRingEnd ℂ (∏ i, magnetic ω (g (τ i)))
  have hW (σ τ) : Integrable (W σ τ) μ.toMeasure :=
    integrable_word_ofFn hi (f ∘ σ) (g ∘ τ)
  rw [moment]
  simp only [List.map_replicate, List.prod_replicate, expand_power, map_sum,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => hW σ τ))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ (fun τ _ => hW σ τ)]
  exact Finset.sum_congr rfl fun τ _ => (moment_ofFn μ (f ∘ σ) (g ∘ τ)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end
