module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage.Small
import Mathlib.Tactic

/-! A disk of radius a costs order a/h² for the inverse-radius part, and
the same amount for the constant 1/a on that disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage

open MeasureTheory Four.Stream

theorem integral_weight {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {r : X → ℝ} {h A a : ℝ}
    (p : Annulus.Input μ r (fun _ => 1) (fun _ => 1) h A) (ha : 0 < a) (hah : a ≤ h) :
    Integrable (fun x => weight a (r x)) μ ∧
      (∫ x, weight a (r x) ∂μ) ≤ 52*A*a/h^2 := by
  let D := {x | r x ≤ a}
  have hm : MeasurableSet D := measurableSet_le p.measurable measurable_const
  have he : (fun x => weight a (r x)) = D.indicator (fun x => 5/a * 1 + 2*(1/r x)) := by
    ext x
    by_cases hx : r x ≤ a <;> simp [weight,D,Set.indicator,hx]
  obtain ⟨hi,hu⟩ := p.limit ha hah
  have hd := p.disk ha hah
  have h₁ : Integrable (fun _ => 5/a * (1:ℝ)) (μ.restrict D) := p.first.restrict.const_mul _
  have h₂ := hi.integrable.const_mul (2:ℝ)
  rw [he,integrable_indicator_iff hm,integral_indicator hm]
  refine ⟨h₁.fun_add h₂, ?_⟩
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 5/a))
    (mul_le_mul_of_nonneg_left hu two_pos.le)).trans_eq ?_
  rw [integral_const,probReal_univ,one_smul]
  have hh := p.pos
  field_simp
  ring

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {ν : Measure (Snapshot N V E)} [IsProbabilityMeasure ν]
    {C A a s B : ℝ} (G : Graph N V E) {u : E → ℝ}

theorem integral_low (h : Spot.Compares G u s B C A ν) (hA : 1 ≤ A) (hC : 1 ≤ C)
    (ha : 0 < a) (hah : a ≤ Spot.size C) (j : Spot.Site V E) :
    Integrable (low G C a j) ν ∧
      (∫ x, low G C a j x ∂ν) ≤ (2:ℝ)^26 * A * C^2 * a := by
  have hp : Annulus.Input ν (radius G C j) (fun _ => 1) (fun _ => 1) (Spot.size C) A :=
    ⟨size_pos hC, zero_le_one.trans hA, (continuous_radius G C j).measurable,
      ae_of_all _ (radius_nonneg G hC j), integrable_const _, integrable_const _,
      ae_of_all _ (fun _ => zero_le_one), ae_of_all _ (fun _ => zero_le_one), (h j).1⟩
  obtain ⟨hi,hu⟩ := integral_weight hp ha hah
  refine ⟨hi,hu.trans ?_⟩
  have hc := zero_lt_one.trans_le hC
  have h₁ := zero_lt_one.trans_le hA
  have he : 52*A*a/(Spot.size C)^2 = (52*1024^2) * A * C^2 * a := by
    unfold Spot.size
    field_simp
  rw [he]
  gcongr
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage
end
