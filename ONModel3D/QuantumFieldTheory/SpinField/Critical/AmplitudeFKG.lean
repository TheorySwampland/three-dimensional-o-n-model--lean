module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.AmplitudeGrid
import NonzeroQFT.SelectionAssociationFinite

/-! Continuous amplitude FKG for an arbitrary product marginal.
On each grid the one-site masses satisfy the lattice identity exactly,
so the finite association theorem applies to the weighted sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AmplitudeGrid

open Filter MeasureTheory
open scoped unitInterval
open ConstructiveQFT.Model.Ising3D.ScalingLimit (sum_mul_le_of_logSupermodular)

variable {V : Type} [Fintype V]

theorem gridLaw_lattice (μ : Measure I) [IsProbabilityMeasure μ] (n : ℕ) (u v : V → Grid n) :
    (gridLaw μ n).real {u} * (gridLaw μ n).real {v} =
      (gridLaw μ n).real {u ⊓ v} * (gridLaw μ n).real {u ⊔ v} := by
  have : IsProbabilityMeasure (μ.map (index n)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_index n).aemeasurable).mpr inferInstance
  simp only [gridLaw,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod,
    ← Finset.prod_mul_distrib,Pi.inf_apply,Pi.sup_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases le_total (u i) (v i) with h | h
  · rw [inf_eq_left.mpr h,sup_eq_right.mpr h]
  · rw [inf_eq_right.mpr h,sup_eq_left.mpr h,mul_comm]

variable {W A B : (V → I) → ℝ}

theorem grid_association (μ : Measure I) [IsProbabilityMeasure μ] (n : ℕ)
    (hW : ∀ x, 0 ≤ W x)
    (hlog : ∀ x y, W x * W y ≤ W (x ⊓ y) * W (x ⊔ y))
    (hA : Monotone A) (hB : Monotone B) :
    (∫ u, (A*W) (level n ∘ u) ∂gridLaw μ n) * (∫ u, (B*W) (level n ∘ u) ∂gridLaw μ n) ≤
      (∫ u, W (level n ∘ u) ∂gridLaw μ n) * ∫ u, (A*B*W) (level n ∘ u) ∂gridLaw μ n := by
  classical
  let T (u : V → Grid n) := level n ∘ u
  let m (u : V → Grid n) := (gridLaw μ n).real {u}
  let D (u : V → Grid n) := m u * W (T u)
  have hm (u) : 0 ≤ m u := measureReal_nonneg
  have ht : Monotone T := fun _ _ h i => monotone_level n (h i)
  have hD (u) : 0 ≤ D u := mul_nonneg (hm u) (hW _)
  have hlat (u v) : D u * D v ≤ D (u ⊓ v) * D (u ⊔ v) := by
    have hi : T (u ⊓ v) = T u ⊓ T v := funext fun i => (monotone_level n).map_inf (u i) (v i)
    have hu : T (u ⊔ v) = T u ⊔ T v := funext fun i => (monotone_level n).map_sup (u i) (v i)
    have he : m u * m v = m (u ⊓ v) * m (u ⊔ v) := gridLaw_lattice μ n u v
    unfold D
    rw [mul_mul_mul_comm,mul_mul_mul_comm (m (u ⊓ v)),he,hi,hu]
    exact mul_le_mul_of_nonneg_left (hlog _ _) (mul_nonneg (hm _) (hm _))
  have hh := sum_mul_le_of_logSupermodular hD hlat (hA.comp ht) (hB.comp ht)
  simpa only [integral_fintype Integrable.of_finite,smul_eq_mul,D,m,T,Pi.mul_apply,
    Function.comp_apply,mul_assoc,mul_left_comm,mul_comm] using hh

theorem association (μ : Measure I) [IsProbabilityMeasure μ]
    (hw : Continuous W) (ha : Continuous A) (hb : Continuous B)
    (hW : ∀ x, 0 ≤ W x)
    (hlog : ∀ x y, W x * W y ≤ W (x ⊓ y) * W (x ⊔ y))
    (hA : Monotone A) (hB : Monotone B) :
    (∫ u, A u * W u ∂Measure.pi fun _ => μ) * (∫ u, B u * W u ∂Measure.pi fun _ => μ) ≤
      (∫ u, W u ∂Measure.pi fun _ => μ) * ∫ u, A u * B u * W u ∂Measure.pi fun _ => μ :=
  le_of_tendsto_of_tendsto' ((integral_limit μ (ha.mul hw)).mul (integral_limit μ (hb.mul hw)))
    ((integral_limit μ hw).mul (integral_limit μ ((ha.mul hb).mul hw)))
    (fun n => grid_association μ n hW hlog hA hB)

theorem opposite (μ : Measure I) [IsProbabilityMeasure μ]
    (hw : Continuous W) (ha : Continuous A) (hb : Continuous B)
    (hW : ∀ x, 0 ≤ W x)
    (hlog : ∀ x y, W x * W y ≤ W (x ⊓ y) * W (x ⊔ y))
    (hA : Monotone A) (hB : Antitone B) :
    (∫ u, W u ∂Measure.pi fun _ => μ) * (∫ u, A u * B u * W u ∂Measure.pi fun _ => μ) ≤
      (∫ u, A u * W u ∂Measure.pi fun _ => μ) * ∫ u, B u * W u ∂Measure.pi fun _ => μ := by
  simpa only [Pi.neg_apply,mul_neg,neg_mul,integral_neg,neg_le_neg_iff] using
    association μ hw ha (show Continuous (fun u => -B u) from hb.neg) hW hlog hA hB.neg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AmplitudeGrid
end
