module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Internal

/-! Expand smeared spin products before taking a limit. Both the sites and
the component labels may repeat, and the coefficients may be signed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

def spinMoment (ν : ProbabilityMeasure (SpinConfiguration N))
    (l : Fin n → Fin N) (x : Fin n → Site) : ℝ :=
  ∫ σ, ∏ j, (σ (x j)).val (l j) ∂ν.toMeasure

/-- Positivity is joint in the insertion labels. -/
def HasPositiveSpinMoments (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin N) (x : Fin n → Site), 0 ≤ spinMoment ν l x

theorem continuous_spinProduct (l : Fin n → Fin N) (x : Fin n → Site) :
    Continuous fun σ : SpinConfiguration N => ∏ j, (σ (x j)).val (l j) :=
  continuous_finsetProd _ fun j _ =>
    (EuclideanSpace.proj (l j)).continuous.comp (continuous_spin N (x j))

theorem continuous_spinMoment (l : Fin n → Fin N) (x : Fin n → Site) :
    Continuous fun ν : ProbabilityMeasure (SpinConfiguration N) => spinMoment ν l x :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_, continuous_spinProduct l x⟩ : C(SpinConfiguration N, ℝ))

theorem HasPositiveSpinMoments.twoPoint_nonneg (h : HasPositiveSpinMoments ν) (x : Site) :
    0 ≤ spinTwoPoint ν x := by
  have hi (i : Fin N) : Integrable (fun σ => (σ 0).val i * (σ x).val i) ν.toMeasure := by
    have hc (y : Site) : Continuous fun σ : SpinConfiguration N => (σ y).val i :=
      (EuclideanSpace.proj i).continuous.comp (continuous_spin N y)
    exact ((hc 0).mul (hc x)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ : SpinConfiguration N) : inner ℝ (σ 0).val (σ x).val =
      ∑ i, (σ 0).val i * (σ x).val i := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp
  simp only [spinTwoPoint, he, integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_nonneg
  intro i _
  simpa only [spinMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    h 2 (fun _ => i) ![0,x]

/-- Expand all coordinates on a single finite set. -/
theorem integral_product_weightedSpin (ν : ProbabilityMeasure (SpinConfiguration N))
    (S : Finset Site) (l : Fin n → Fin N) (c : Fin n → Site → ℝ) :
    (∫ σ, ∏ i, weightedSpin S (c i) σ (l i) ∂ν.toMeasure) =
      ∑ z : Fin n → ↥S, (∏ i, c i (z i).val) * spinMoment ν l (fun i => (z i).val) := by
  let P (z : Fin n → ↥S) (σ : SpinConfiguration N) := ∏ i, (σ (z i).val).val (l i)
  have hi (z : Fin n → ↥S) : Integrable (P z) ν.toMeasure :=
    (continuous_spinProduct l (fun i => (z i).val)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (σ : SpinConfiguration N) :
      (∏ i, weightedSpin S (c i) σ (l i)) =
        ∑ z : Fin n → ↥S, (∏ i, c i (z i).val) * P z σ := by
    have hsum (i : Fin n) : weightedSpin S (c i) σ (l i) =
        ∑ x : ↥S, c i x.val * (σ x.val).val (l i) := by
      rw [weightedSpin_apply]
      exact (Finset.sum_coe_sort S (fun x => c i x * (σ x).val (l i))).symm
    simp only [hsum, Fintype.prod_sum, Finset.prod_mul_distrib, P]
  simp_rw [he]
  rw [integral_finsetSum _ (fun z _ => (hi z).const_mul _)]
  simp only [integral_const_mul, spinMoment, P]

/-- In a ferromagnetic limit, changing the finite coefficients to their
absolute values can only increase the signed single-coordinate moment. -/
theorem HasPositiveSpinMoments.power_le_abs (h : HasPositiveSpinMoments ν)
    (i : Fin N) (S : Finset Site) (c : Site → ℝ) (m : ℕ) :
    (∫ σ, (weightedSpin S c σ i)^m ∂ν.toMeasure) ≤
      ∫ σ, (weightedSpin S (fun x => |c x|) σ i)^m ∂ν.toMeasure := by
  have he (w : Site → ℝ) := integral_product_weightedSpin ν S (fun _ : Fin m => i) (fun _ => w)
  simp only [Fin.prod_const] at he
  rw [he, he]
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_right _ (h _ _ _)
  rw [← Finset.abs_prod]
  exact le_abs_self _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
