module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Power
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Bond
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Law
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! The charge bound of embedding/charge-axis.md, lines 50–57. The
conditional aligned comparison allows arbitrary nonnegative radii.
Jensen then passes the bound to a mixture of environments. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory Set
open QuantumFieldTheory.SpinField.Critical.Amplitude (coupling coupling_nonneg)

/-- At fixed radii every edge strength is nonnegative, including
the edges to the aligned exterior. -/
theorem aligned_charge_bound {β : ℝ} (hβ : 0 ≤ β) (D : Finset Site)
    {ρ : Site → ℝ} (hρ : 0 ≤ ρ) (p : XY.Charge ↥D) (l : ℕ) :
    let A := fun q => XY.angleAverage (XY.bondCharge D) (coupling β D ρ) 1 (XY.realTest q 1)
    A p ∈ Icc (0 : ℝ) 1 ∧ A (p ^ l) ∈ Icc (0 : ℝ) 1 ∧ A p ^ (l ^ 2) ≤ A (p ^ l) := by
  have ha := coupling_nonneg hβ D hρ
  have hm (q : XY.Charge ↥D) :
      XY.fourier (XY.bondCharge D) (coupling β D ρ) q ∈ Icc (0 : ℝ) 1 :=
    ⟨XY.fourier_nonneg _ ha q, XY.Current.fourier_le_one _ _ _⟩
  dsimp only
  simp only [← XY.fourier_eq]
  exact ⟨hm p, hm (p ^ l), XY.fourier_power_le _ ha p l⟩

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem integrable_unit {f : Ω → ℝ} (hf : Measurable f)
    (h : ∀ᵐ x ∂μ, f x ∈ Icc (0 : ℝ) 1) : Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable 1 ?_
  filter_upwards [h] with x hx
  rw [Real.norm_of_nonneg hx.1]
  exact hx.2

theorem integral_charge_bound {r A B : Ω → ℝ}
    (hr : Measurable r) (hA : Measurable A) (hB : Measurable B)
    (hr' : ∀ᵐ x ∂μ, r x ∈ Icc (0 : ℝ) 1) (hA' : ∀ᵐ x ∂μ, A x ∈ Icc (0 : ℝ) 1)
    (hB' : ∀ᵐ x ∂μ, B x ∈ Icc (0 : ℝ) 1) {l : ℕ} (hl : 0 < l)
    (hBA : ∀ᵐ x ∂μ, A x ^ (l ^ 2) ≤ B x) :
    (∫ x, r x * A x ∂μ) ^ (l ^ 2) ≤ ∫ x, r x ^ l * B x ∂μ := by
  have ha : ∀ᵐ x ∂μ, r x * A x ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hr', hA'] with x hx hy
    exact ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩
  have hi : Integrable (fun x => (r x * A x) ^ (l ^ 2)) μ := by
    refine integrable_unit μ ((hr.mul hA).pow_const _) ?_
    filter_upwards [ha] with x hx
    exact ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩
  have hj : Integrable (fun x => r x ^ l * B x) μ := by
    refine integrable_unit μ ((hr.pow_const _).mul hB) ?_
    filter_upwards [hr', hB'] with x hx hy
    exact ⟨mul_nonneg (pow_nonneg hx.1 _) hy.1,
      (mul_le_of_le_one_left hy.1 (pow_le_one₀ hx.1 hx.2)).trans hy.2⟩
  have hpow : ConvexOn ℝ (Ici 0) (fun z : ℝ => z ^ (l ^ 2)) := convexOn_pow _
  refine (hpow.map_integral_le (continuousOn_pow _) isClosed_Ici
    (ha.mono fun _ h => h.1) (integrable_unit μ (hr.mul hA) ha) hi).trans ?_
  refine integral_mono_ae hi hj ?_
  filter_upwards [hr', hA', hBA] with x hx hy h
  rw [mul_pow]
  have hle : l ≤ l ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right l hl
  exact mul_le_mul (pow_le_pow_of_le_one hx.1 hx.2 hle) h
    (pow_nonneg hy.1 _) (pow_nonneg hx.1 _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
