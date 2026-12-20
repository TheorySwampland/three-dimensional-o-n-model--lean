module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Lattice
import NonzeroQFT.MomentBound
import NonzeroQFT.MomentTruncation

/-! Product moments from one-component even moments. The estimate is
made before taking the limit, with no independence or sign assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {laws : ℕ → FieldLaw N} {μ : FieldLaw N}

/-- A finite product of vector readings is controlled by individual
coordinate readings of the same total degree. -/
theorem sq_product_le_component_sum {n : ℕ} [Nonempty (Fin n)]
    (ω : Field N) (f : Fin n → SpinTest N) :
    (∏ i, ω (f i)) ^ 2 ≤ (N : ℝ) ^ (2*n) *
      ∑ b : Fin n × Fin N, (ω (componentTest b.2 (projectTest b.2 (f b.1)))) ^ (2*n) := by
  let v (b : Fin n × Fin N) := ω (componentTest b.2 (projectTest b.2 (f b.1)))
  have : Nonempty (Fin (N : ℕ)) := ⟨⟨0, N.pos⟩⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|)
    Finset.univ_nonempty
  have h (i : Fin n) : |ω (f i)| ≤ (N : ℝ) * |v b| := by
    have he : ω (f i) = ∑ j : Fin N, v (i,j) := by
      dsimp only [v]
      rw [← map_sum, sum_component_project]
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ (fun j : Fin N => |v (i,j)|) |v b|
        (fun j _ => hmax (i,j) (Finset.mem_univ _))
  calc
    (∏ i, ω (f i)) ^ 2 = ∏ i, |ω (f i)| ^ 2 := by simp [Finset.prod_pow]
    _ ≤ ∏ _ : Fin n, ((N : ℝ) * |v b|)^2 :=
      Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
        (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (h i) 2)
    _ = (N : ℝ) ^ (2*n) * v b ^ (2*n) := by
      rw [Fin.prod_const, ← pow_mul, mul_pow, (even_two_mul n).pow_abs]
    _ ≤ (N : ℝ) ^ (2*n) * ∑ j, v j ^ (2*n) :=
      mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => (even_two_mul n).pow_nonneg (v j)) hb)
        (by positivity)

/-- Even moment bounds on each scalar probe in each component suffice for
a uniform second-moment bound on every mixed product of vector readings. -/
theorem product_sq_bound
    (h : ∀ (i : Fin N) (k : ℕ) (f : RealTest), ∃ C : ℝ, ∀ j,
      Integrable (fun ω : Field N => (ω (componentTest i f))^(2*k)) (laws j).toMeasure ∧
      (∫ ω, (ω (componentTest i f))^(2*k) ∂(laws j).toMeasure) ≤ C)
    {n : ℕ} (f : Fin n → SpinTest N) :
    ∃ C : ℝ, ∀ j,
      Integrable (fun ω : Field N => (∏ i, ω (f i))^2) (laws j).toMeasure ∧
      (∫ ω, (∏ i, ω (f i))^2 ∂(laws j).toMeasure) ≤ C := by
  by_cases hn : n = 0
  · subst n
    exact ⟨1, fun j => by simp⟩
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let v (b : Fin n × Fin N) (ω : Field N) :=
    (ω (componentTest b.2 (projectTest b.2 (f b.1)))) ^ (2*n)
  choose C hC using fun b : Fin n × Fin N => h b.2 n (projectTest b.2 (f b.1))
  refine ⟨(N : ℝ)^(2*n) * ∑ b, C b, fun j => ?_⟩
  have hi (b) : Integrable (v b) (laws j).toMeasure := (hC b j).1
  have hs := (integrable_finsetSum Finset.univ (fun b _ => hi b)).const_mul ((N : ℝ)^(2*n))
  have hle := fun ω : Field N => sq_product_le_component_sum ω f
  have hsq := hs.mono_nonneg ((OrderedPhase.continuous_product f).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hle)
  refine ⟨hsq, (integral_mono hsq hs hle).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun b _ => hi b)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => (hC b j).2) (by positivity)

/-- No further extraction is needed for unbounded mixed moments once the
joint laws converge and each component has uniform even moments. -/
theorem hasFieldLimit_of_even_moments (hw : Tendsto laws atTop (𝓝 μ))
    (h : ∀ (i : Fin N) (k : ℕ) (f : RealTest), ∃ C : ℝ, ∀ j,
      Integrable (fun ω : Field N => (ω (componentTest i f))^(2*k)) (laws j).toMeasure ∧
      (∫ ω, (ω (componentTest i f))^(2*k) ∂(laws j).toMeasure) ≤ C) :
    HasFieldLimit atTop laws μ := by
  refine ⟨hw, fun n f => ?_⟩
  let g (ω : Field N) := ∏ i, ω (f i)
  have hg : Continuous g := OrderedPhase.continuous_product f
  obtain ⟨C,hC⟩ := product_sq_bound h f
  have hl := NonzeroQFT.integrable_sq_and_integral_le_of_tendsto hw hg
    (fun j => (hC j).1) (fun j => (hC j).2)
  have hi (ρ : FieldLaw N) (hs : Integrable (fun ω => g ω ^ 2) ρ.toMeasure) :
      Integrable g ρ.toMeasure :=
    ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hs).integrable (by norm_num)
  exact ⟨hi μ hl.1, fun j => hi _ (hC j).1,
    NonzeroQFT.tendsto_integral_of_sq_bounds hw hg hl hC⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
