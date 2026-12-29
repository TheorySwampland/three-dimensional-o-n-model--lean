module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Symmetry

/-!
# Local observables of the joint theory

Each spin, bond current and local tensor is a bounded measurable function
of finitely many spins near its site. Products are therefore integrable.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : LocalTensor} {n : ℕ}

theorem observable_measurable (hU : IsLocalTensor ν U) (z : Spacing → Spacing) (a : Spacing)
    (l : Label) (p : Site) : Measurable (observable z U a l p) := by
  rcases l with l | A
  · exact (Current.Assembly.continuous_observable z a l p).measurable
  · have hs : Measurable fun (σ : SpinConfiguration 2) (x : Site) => σ (p + x) :=
      Measurable.of_eval fun x => measurable_pi_apply (p + x)
    exact (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      ((hU.measurable i j).comp hs).const_mul (A i j)).const_mul (a.val⁻¹ ^ 3)

theorem observable_bounded (hU : IsLocalTensor ν U) (z : Spacing → Spacing) (a : Spacing)
    (l : Label) (p : Site) : ∃ c : ℝ, ∀ σ, |observable z U a l p σ| ≤ c := by
  rcases l with l | A
  · obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn
      (Current.Assembly.continuous_observable z a l p).continuousOn
    exact ⟨c, fun σ => hc σ (Set.mem_univ σ)⟩
  · obtain ⟨c, hc⟩ := hU.bounded
    refine ⟨|a.val⁻¹ ^ 3| * ∑ i, ∑ j, |A i j| * c, fun σ => ?_⟩
    change |a.val⁻¹ ^ 3 * ∑ i, ∑ j, A i j * U (fun x => σ (p + x)) i j| ≤ _
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hc _ i j) (abs_nonneg _)

/-- One radius contains the support of all three kinds of observables. -/
theorem exists_range (hU : IsLocalTensor ν U) (z : Spacing → Spacing) :
    ∃ r : ℕ, ∀ (a : Spacing) (l : Label) (p : Site) (σ τ : SpinConfiguration 2),
      (∀ x ∈ box r, σ (p + x) = τ (p + x)) →
        observable z U a l p σ = observable z U a l p τ := by
  obtain ⟨r, hr⟩ := hU.support
  have hb {s : ℕ} {x : Site} : x ∈ box s ↔ ∀ i, -(s : ℤ) ≤ x i ∧ x i ≤ s := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨r + 1, fun a l p σ τ h => ?_⟩
  have h₀ : σ p = τ p := by
    have := h 0 (hb.mpr fun i => by simp only [Pi.zero_apply]; omega)
    rwa [add_zero] at this
  rcases l with (v | ⟨⟨⟩, u⟩) | A
  · change (z a).val * (∑ i, v i * (σ p).val i) = (z a).val * ∑ i, v i * (τ p).val i
    rw [h₀]
  · have h₁ (i : Fin 3) : σ (p + Pi.single i 1) = τ (p + Pi.single i 1) :=
      h _ (hb.mpr fun j => by
        rcases eq_or_ne j i with rfl | hj
        · rw [Pi.single_eq_same]; omega
        · rw [Pi.single_eq_of_ne hj]; omega)
    change a.val⁻¹ ^ 2 * (∑ i, u i * Current.bond betaChi i p σ) =
      a.val⁻¹ ^ 2 * ∑ i, u i * Current.bond betaChi i p τ
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [Current.Assembly.bond_det, Current.Assembly.bond_det, h₀, h₁]
  · change a.val⁻¹ ^ 3 * (∑ i, ∑ j, A i j * U (fun x => σ (p + x)) i j) =
      a.val⁻¹ ^ 3 * ∑ i, ∑ j, A i j * U (fun x => τ (p + x)) i j
    rw [hr _ (fun x => τ (p + x)) fun x hx => h x (hb.mpr fun i => by
      have := hb.mp hx i
      push_cast
      omega)]

theorem word_measurable (hU : IsLocalTensor ν U) (z : Spacing → Spacing) (a : Spacing)
    (l : Fin n → Label) (p : Fin n → Site) :
    Measurable fun σ => ∏ i, observable z U a (l i) (p i) σ :=
  Finset.measurable_prod _ fun i _ => observable_measurable hU z a (l i) (p i)

theorem word_bounded (hU : IsLocalTensor ν U) (z : Spacing → Spacing) (a : Spacing)
    (l : Fin n → Label) (p : Fin n → Site) :
    ∃ c : ℝ, ∀ σ, |∏ i, observable z U a (l i) (p i) σ| ≤ c := by
  choose c hc using fun i => observable_bounded hU z a (l i) (p i)
  refine ⟨∏ i, c i, fun σ => ?_⟩
  rw [Finset.abs_prod]
  gcongr with i _
  exact hc i σ

theorem word_integrable (hU : IsLocalTensor ν U) (z : Spacing → Spacing) (a : Spacing)
    (l : Fin n → Label) (p : Fin n → Site) :
    Integrable (fun σ => ∏ i, observable z U a (l i) (p i) σ) ν.toMeasure := by
  obtain ⟨c, hc⟩ := word_bounded hU z a l p
  exact Integrable.of_bound (word_measurable hU z a l p).aestronglyMeasurable c
    (Eventually.of_forall hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror
end
