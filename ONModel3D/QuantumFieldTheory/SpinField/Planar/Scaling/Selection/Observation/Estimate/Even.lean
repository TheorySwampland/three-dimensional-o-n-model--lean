module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even.Word

/-! The distant scalar contribution to a lattice magnetic word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even

open MeasureTheory Filter
open NonGaussian (betaChi)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {X Y : Observable} {l r k : ℕ} {x : Site} {C q : ℝ}

open Thermal.Dose.Transport (magnet magnet_pos)

/-- A single exponent and two constants work for all finite words,
including words whose probe radii remain bounded in lattice units. -/
theorem far_word (hν : IsFreeBoundaryState betaChi ν) :
    ∃ ε C D : ℝ, 0 < ε ∧ 0 < C ∧ 0 < D ∧
      ∀ {n l h r : ℕ} {x : Site} {X : Observable} (k : Fin n → Fin 2) (y : Fin n → Site),
      1 ≤ h → 16*h ≤ l → l ≤ r → 20*(r:ℝ) < ‖x‖ →
      IsScalarProbe X → DependsOn X (box r : Set Site) →
      (∫ σ, X σ ∂ν.toMeasure) = 0 → (∀ i, y i ∈ box (l/4)) →
      (∀ i j, i ≠ j → 8*(h:ℝ) ≤ ‖y i - y j‖) →
      |∫ σ, shift x X σ * (∏ i, (σ (y i)).val (k i)) ∂ν.toMeasure| ≤
        C * ((l:ℝ)/r)^(1+ε) * prediction X r * (D * magnet ν h)^n := by
  obtain ⟨ε,C,hε,hC,hp⟩ := pairing_bound hν
  obtain ⟨D,hD,hw⟩ := word_bound hν
  refine ⟨ε,C,D,hε,hC,hD,?_⟩
  intro n l h r x X k y hh hl hr hx hX hs hm hy hsep
  have hc := hp (by omega : 2 ≤ l) hr hx hX hs hm
    (word_bounded k y) (word_depends k y hy)
  rw [mul_pow D]
  exact hc.trans (mul_le_mul_of_nonneg_left (hw k y hh hl hy hsep)
    (mul_nonneg (by positivity) (prediction_nonneg X r)))

/-- The same estimate with the common magnetic unit fixed before
taking the product, as in a normalized lattice correlation. -/
theorem scaled_word (hν : IsFreeBoundaryState betaChi ν) :
    ∃ ε C D : ℝ, 0 < ε ∧ 0 < C ∧ 0 < D ∧
      ∀ {n l h r : ℕ} {x : Site} {X : Observable} {a : ℝ}
        (k : Fin n → Fin 2) (y : Fin n → Site), 0 < a →
      1 ≤ h → 16*h ≤ l → l ≤ r → 20*(r:ℝ) < ‖x‖ →
      IsScalarProbe X → DependsOn X (box r : Set Site) →
      (∫ σ, X σ ∂ν.toMeasure) = 0 → (∀ i, y i ∈ box (l/4)) →
      (∀ i j, i ≠ j → 8*(h:ℝ) ≤ ‖y i - y j‖) →
      |∫ σ, shift x X σ * (∏ i, ((σ (y i)).val (k i) / a)) ∂ν.toMeasure| ≤
        C * ((l:ℝ)/r)^(1+ε) * prediction X r * (D * (magnet ν h / a))^n := by
  obtain ⟨ε,C,D,hε,hC,hD,hp⟩ := far_word hν
  refine ⟨ε,C,D,hε,hC,hD,?_⟩
  intro n l h r x X a k y ha hh hl hr hx hX hs hm hy hsep
  simp only [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← mul_div_assoc,integral_div,abs_div,abs_of_pos (pow_pos ha n),div_pow]
  exact div_le_div_of_nonneg_right (hp k y hh hl hr hx hX hs hm hy hsep)
    (pow_nonneg ha.le n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even
