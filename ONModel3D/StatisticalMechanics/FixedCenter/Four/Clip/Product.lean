module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Column
import Mathlib.Tactic

/-! Normalization of independent cutoff weights on any finite set of real
coordinates. No restriction on how many paths are retained is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology

open Finset
variable {ι : Type} {m : ℕ} {Δ b K L A : ℝ}

theorem κ_nonneg (m : ℕ) (Δ K : ℝ) : 0 ≤ κ m Δ K := integral_nonneg fun _ => χ_nonneg _ _ _

theorem normalized_nonneg (Δ K : ℝ) (S : Finset ι) (W : Sample m ι) :
    0 ≤ normalized Δ K S W :=
  div_nonneg (weight_nonneg _ _ _) (pow_nonneg (κ_nonneg _ _ _) _)

theorem normalized_eq (Δ K : ℝ) (S : Finset ι) (W : Sample m ι) :
    normalized Δ K S W = ∏ i ∈ S, χ K W i / κ m Δ K := by
  rw [prod_div_distrib, prod_const]
  rfl

theorem normalized_le {S : Finset ι} (hκ : 1/2 ≤ κ m Δ K) (W : Sample m ι) :
    normalized Δ K S W ≤ 2 ^ S.card := by
  have h : 0 < κ m Δ K := by linarith only [hκ]
  rw [normalized,div_le_iff₀ (by positivity),← mul_pow]
  exact (weight_le_one _ _ _).trans (one_le_pow₀ (by linarith only [hκ]))

variable [Fintype ι]

theorem integral_χ (m : ℕ) (Δ K : ℝ) (i : ι) :
    (∫ W, χ K W i ∂law m ι Δ) = κ m Δ K := by
  have hp := column_preserving m Δ i
  have he := integral_map (μ := law m ι Δ) hp.measurable.aemeasurable
    (continuous_χ K ()).aestronglyMeasurable
  rw [hp.map_eq] at he
  simpa only [χ_column,κ] using he.symm

theorem integral_weight (m : ℕ) (Δ K : ℝ) (S : Finset ι) :
    (∫ W, weight K S W ∂law m ι Δ) = κ m Δ K ^ S.card := by
  classical
  let f (i : ι) (y : Column m) := if i ∈ S then χ K y () else 1
  let g (y : ι → Column m) := ∏ i, f i (y i)
  have he (W : Sample m ι) : weight K S W = g (table m ι W) := by
    change _ = ∏ i, if i ∈ S then χ K (column W i) () else 1
    simp only [χ_column,prod_ite_mem,univ_inter,weight]
  have ht (i) : (∫ y, f i y ∂law m Unit Δ) = if i ∈ S then κ m Δ K else 1 := by
    by_cases hi : i ∈ S <;> simp [f,hi,κ]
  simp only [he]
  rw [(table_preserving m ι Δ).integral_comp' g]
  unfold g
  rw [integral_fintype_prod_eq_prod f]
  simp only [ht,prod_ite_mem,univ_inter,prod_const]

theorem integral_normalized (m : ℕ) (Δ K : ℝ) (S : Finset ι) (hκ : 0 < κ m Δ K) :
    (∫ W, normalized Δ K S W ∂law m ι Δ) = 1 := by
  unfold normalized
  rw [integral_div, integral_weight, div_self (pow_ne_zero _ hκ.ne')]

theorem integrable_χ (m : ℕ) (Δ K : ℝ) (i : ι) :
    Integrable (fun W => χ K W i) (law m ι Δ) :=
  Integrable.of_bound (continuous_χ K i).aestronglyMeasurable 1 (ae_of_all _ fun W => by
    rw [Real.norm_of_nonneg (χ_nonneg _ _ _)]
    exact χ_le_one _ _ _)

theorem integrable_weight (m : ℕ) (Δ K : ℝ) (S : Finset ι) :
    Integrable (weight K S) (law m ι Δ) :=
  Integrable.of_bound (continuous_weight K S).aestronglyMeasurable 1 (ae_of_all _ fun W => by
    rw [Real.norm_of_nonneg (weight_nonneg _ _ _)]
    exact weight_le_one _ _ _)

theorem integrable_normalized (m : ℕ) (Δ K : ℝ) (S : Finset ι) :
    Integrable (normalized Δ K S) (law m ι Δ) :=
  (integrable_weight m Δ K S).div_const _

theorem lintegral_normalized (m : ℕ) (Δ K : ℝ) (S : Finset ι) (hκ : 0 < κ m Δ K) :
    (∫⁻ W, ENNReal.ofReal (normalized Δ K S W) ∂law m ι Δ) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_normalized m Δ K S)
    (ae_of_all _ (normalized_nonneg _ _ _)), integral_normalized _ _ _ _ hκ, ENNReal.ofReal_one]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip
end
