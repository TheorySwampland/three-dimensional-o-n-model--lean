module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Motion

/-! First-moment estimates for the rows of an ordered finite table.
Taking the expectation row by row avoids a common pointwise maximum
over the indices of a long table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    {E F : ℝ}

structure MeanAbs (μ : Measure Ω) (f : Ω → ℝ) (E : ℝ) : Prop where
  integrable : Integrable f μ
  bound : (∫ p, |f p| ∂μ) ≤ E

theorem MeanAbs.zero (hE : 0 ≤ E) : MeanAbs μ (fun _ => (0 : ℝ)) E :=
  ⟨integrable_zero Ω ℝ μ, by simpa only [abs_zero, integral_zero] using hE⟩

theorem MeanAbs.add (h : MeanAbs μ f E) (k : MeanAbs μ g F) :
    MeanAbs μ (fun p => f p + g p) (E + F) := by
  refine ⟨h.integrable.add k.integrable, ?_⟩
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (h.integrable.abs.add k.integrable.abs) (.of_forall fun p => abs_add_le _ _)).trans ?_
  rw [integral_add' h.integrable.abs k.integrable.abs]
  exact add_le_add h.bound k.bound

theorem MeanAbs.sub (h : MeanAbs μ f E) (k : MeanAbs μ g F) :
    MeanAbs μ (fun p => f p - g p) (E + F) := by
  refine ⟨h.integrable.sub k.integrable, ?_⟩
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (h.integrable.abs.add k.integrable.abs) (.of_forall fun p => abs_sub _ _)).trans ?_
  rw [integral_add' h.integrable.abs k.integrable.abs]
  exact add_le_add h.bound k.bound

theorem MeanAbs.mul (h : MeanAbs μ f E) {c a : ℝ} (hc : |c| ≤ a) :
    MeanAbs μ (fun p => c * f p) (a * E) := by
  refine ⟨h.integrable.const_mul _, ?_⟩
  simp only [abs_mul, integral_const_mul]
  exact mul_le_mul hc h.bound (integral_nonneg fun _ => abs_nonneg _)
    ((abs_nonneg _).trans hc)

theorem MeanAbs.div (h : MeanAbs μ f E) {c : ℝ} (hc : 0 < c) :
    MeanAbs μ (fun p => f p / c) (E / c) := by
  refine ⟨h.integrable.div_const c, ?_⟩
  simp only [abs_div, abs_of_pos hc, integral_div]
  exact div_le_div_of_nonneg_right h.bound hc.le

theorem MeanAbs.sum {ι : Type*} [Fintype ι] {u : Ω → ι → ℝ}
    (h : ∀ i, MeanAbs μ (fun p => u p i) E) :
    MeanAbs μ (fun p => ∑ i, u p i) (Fintype.card ι * E) := by
  refine ⟨integrable_finsetSum _ fun i _ => (h i).integrable, ?_⟩
  have hi : Integrable (fun p => ∑ i, |u p i|) μ :=
    integrable_finsetSum _ fun i _ => (h i).integrable.abs
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hi
    (.of_forall fun _ => Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [integral_finsetSum _ fun i _ => (h i).integrable.abs]
  refine (Finset.sum_le_sum (fun i _ => (h i).bound)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {I : Type} [Fintype I] {D : Ω → Table I} {J : Jet} {H : Potential}

/-- The position argument can depend on the observation. -/
theorem MeanAbs.vertex (U : ∀ p, Ordered (D p))
    (hv : ∀ j a b, MeanAbs μ (fun p => vertexChain J ((D p).pos j) (probe a) (probe b) *
      (U p).totalPair j a b) E) :
    MeanAbs μ (fun p => (D p).pairError J) (36 * Fintype.card I * E) := by
  simp_rw [fun p => (U p).error_pair J]
  have he : 36 * Fintype.card I * E =
      Fintype.card I * (Fintype.card Label * (Fintype.card Label * E)) := by
    norm_num [Label]
    ring
  rw [he]
  apply MeanAbs.sum
  intro j
  apply MeanAbs.sum
  intro a
  exact MeanAbs.sum (hv j a)

theorem MeanAbs.edge (U : ∀ p, Ordered (D p)) (hH : ∀ x y, H y x = -H x y) (hF : 0 ≤ F)
    (he : ∀ j k, j ≠ k → ∀ a b c, MeanAbs μ (fun p =>
      edgeChain J H ((D p).pos j) ((D p).pos k) (probe a) (probe b) (probe c) *
        (U p).totalTriple j k a b c) F) :
    MeanAbs μ (fun p => (D p).tripleError J H) (108 * (Fintype.card I : ℝ) ^ 2 * F) := by
  simp_rw [fun p => (U p).error_triple J hH]
  have eq : 108 * (Fintype.card I : ℝ) ^ 2 * F = (Fintype.card I *
      (Fintype.card I * (Fintype.card Label * (Fintype.card Label * (Fintype.card Label * F))))) /
        2 := by
    norm_num [Label]
    ring
  rw [eq]
  apply MeanAbs.div _ two_pos
  apply MeanAbs.sum
  intro j
  apply MeanAbs.sum
  intro k
  apply MeanAbs.sum
  intro a
  apply MeanAbs.sum
  intro b
  apply MeanAbs.sum
  intro c
  by_cases hj : j = k
  · subst k
    simp only [edgeChain_diag J hH, zero_mul]
    exact MeanAbs.zero hF
  exact he j k hj a b c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
