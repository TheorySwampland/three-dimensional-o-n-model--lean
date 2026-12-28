module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Limit

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory
open scoped Topology ContDiff

/-! Bounds for fixed tensor polarizations imply a common integrable bound for
the split density on separated test supports. -/

variable (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) {n : ℕ}

/-- An eventual compact bound only for constant polarizations and magnetic spectators.
This is weaker than uniform convergence of the point splitting. -/
def HasSplitBound : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin 2) (L : Set (Point 2 × Config 2 n)), IsCompact L →
    (∀ p ∈ L, Function.Injective (Fin.cons p.1 p.2)) → ∀ A : Tensor, A.IsSymm →
      ∃ C : ℝ, ∀ᶠ h in 𝓝[>] 0, ∀ p ∈ L,
        ‖splitStress G Δ B h A p.1 (.inl ∘ l) p.2‖ ≤ C

namespace Insertion

/-- The natural support of a tensor test and the magnetic windows. -/
def testSupport (f : Fin n → SpinTest 2) (A : Point 2 → Tensor) :
    Set (Point 2 × Config 2 n) :=
  tsupport A ×ˢ {y | ∀ i, y i ∈ tsupport ⇑(f i)}

theorem testSupport_compact {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) : IsCompact (testSupport f A) :=
  IsCompact.prod hA.1 (isCompact_pi_infinite hf)

theorem splitDensity_outside {f : Fin n → SpinTest 2} {A : Point 2 → Tensor} (h : ℝ)
    {p : Point 2 × Config 2 n} (hp : p ∉ testSupport f A) :
    splitDensity G Δ B f A h p = 0 := by
  by_cases hx : p.1 ∈ tsupport A
  · have hn : ¬∀ i, p.2 i ∈ tsupport ⇑(f i) := fun hy => hp ⟨hx, hy⟩
    obtain ⟨i, hi⟩ := not_forall.mp hn
    apply Finset.sum_eq_zero
    intro l _
    have hz : ∏ j, f j (p.2 j) (l j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [image_eq_zero_of_notMem_tsupport hi]; rfl)
    exact mul_eq_zero_of_right _ hz
  · simp [splitDensity, spinTestDensity, image_eq_zero_of_notMem_tsupport hx]

/-- A symmetric pair of matrix units. Both summands are retained on the diagonal. -/
def pair (k : Fin 3 × Fin 3) : Tensor :=
  Matrix.single k.1 k.2 1 + Matrix.single k.2 k.1 1

theorem pair_symm (k : Fin 3 × Fin 3) : (pair k).IsSymm := by
  simp only [Matrix.IsSymm, pair, Matrix.transpose_add, Matrix.transpose_single, add_comm]

theorem sum_pair (A : Tensor) (hA : A.IsSymm) :
    ∑ k : Fin 3 × Fin 3, (A k.1 k.2 / 2) • pair k = A := by
  ext i j
  simp only [pair, smul_add, Matrix.smul_single, smul_eq_mul, mul_one,
    Finset.sum_add_distrib, Matrix.add_apply, Matrix.sum_apply, Matrix.single_apply,
    Fintype.sum_prod_type]
  simp [ite_and, hA.apply i j]

variable {G Δ B}

/-- Fixed polarizations suffice to treat a tensor varying with its center. -/
theorem split_window_bound (hb : HasSplitBound G Δ B) {A : Point 2 → Tensor} (hA : IsWindow A)
    (l : Fin n → Fin 2) {L : Set (Point 2 × Config 2 n)} (hL : IsCompact L)
    (hd : ∀ p ∈ L, Function.Injective (Fin.cons p.1 p.2)) :
    ∃ C : ℝ, ∀ᶠ h in 𝓝[>] 0, ∀ p ∈ L,
      ‖splitStress G Δ B h (A p.1) p.1 (.inl ∘ l) p.2‖ ≤ C := by
  choose C hC using fun k => hb n l L hL hd (pair k) (pair_symm k)
  have hM (k : Fin 3 × Fin 3) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ L, ‖A p.1 k.1 k.2 / 2‖ ≤ M := by
    obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn
      (((hA.continuous_entry k.1 k.2).comp continuous_fst).div_const 2).continuousOn
    exact ⟨|M|, abs_nonneg _, fun p hp => (hM p hp).trans (le_abs_self _)⟩
  choose M hM₀ hM' using hM
  refine ⟨∑ k, M k * C k, ?_⟩
  filter_upwards [eventually_all.mpr hC] with h hC' p hp
  change ‖splitLinear G Δ B h p.1 (.inl ∘ l) p.2 (A p.1)‖ ≤ _
  rw [← sum_pair (A p.1) (hA.2.1 _), map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro k _
  rw [map_smul, norm_smul]
  exact mul_le_mul (hM' k p hp) (hC' k p hp) (norm_nonneg _) (hM₀ k)


theorem split_density_bound (hb : HasSplitBound G Δ B) {A : Point 2 → Tensor} (hA : IsWindow A)
    (f : Fin n → SpinTest 2) {L : Set (Point 2 × Config 2 n)} (hL : IsCompact L)
    (hd : ∀ p ∈ L, Function.Injective (Fin.cons p.1 p.2)) :
    ∃ C : ℝ, ∀ᶠ h in 𝓝[>] 0, ∀ p ∈ L, ‖splitDensity G Δ B f A h p‖ ≤ C := by
  choose C hC using fun l => split_window_bound hb hA l hL hd
  have hM (l : Fin n → Fin 2) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ L, ‖∏ i, f i (p.2 i) (l i)‖ ≤ M := by
    have hc : Continuous fun p : Point 2 × Config 2 n => ∏ i, f i (p.2 i) (l i) := by
      fun_prop
    obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨|M|, abs_nonneg _, fun p hp => (hM p hp).trans (le_abs_self _)⟩
  choose M hM₀ hM' using hM
  refine ⟨∑ l, C l * M l, ?_⟩
  filter_upwards [eventually_all.mpr hC] with h hC' p hp
  unfold splitDensity spinTestDensity
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro l _
  rw [norm_mul]
  exact mul_le_mul (hC' l p hp) (hM' l p hp) (norm_nonneg _)
    ((norm_nonneg _).trans (hC' l p hp))

/-- The compact indicator majorizes the density everywhere, without any
convention for the value of the kernel at a collision. -/
theorem split_dominator (hb : HasSplitBound G Δ B)
    {f : Fin n → SpinTest 2} (hf : ∀ i, HasCompactSupport ⇑(f i))
    {A : Point 2 → Tensor} (hA : IsWindow A)
    (hd : ∀ x ∈ tsupport A, ∀ y : Config 2 n, (∀ i, y i ∈ tsupport ⇑(f i)) →
      Function.Injective (Fin.cons x y)) :
    ∃ b : Point 2 × Config 2 n → ℝ, Integrable b ∧
      ∀ᶠ h in 𝓝[>] 0, ∀ p, ‖splitDensity G Δ B f A h p‖ ≤ b p := by
  have hL := testSupport_compact hf hA
  obtain ⟨C, hC⟩ := split_density_bound hb hA f hL fun p hp => hd p.1 hp.1 p.2 hp.2
  refine ⟨(testSupport f A).indicator (fun _ => C),
    (integrableOn_const hL.measure_lt_top.ne).integrable_indicator hL.measurableSet, ?_⟩
  filter_upwards [hC] with h hh p
  by_cases hp : p ∈ testSupport f A
  · rw [Set.indicator_of_mem hp]
    exact hh p hp
  · rw [Set.indicator_of_notMem hp, splitDensity_outside G Δ B h hp, norm_zero]

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
