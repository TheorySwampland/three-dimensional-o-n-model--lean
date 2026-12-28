module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Replica

/-! For two bounded scores the probability of disagreement of the
associated Bernoulli trials bounds their mean distance. A common
event bounds this probability from above. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → ℝ}

def discord (μ : Measure Ω) (X Y : Ω → ℝ) :=
  (∫ x, X x ∂μ) + (∫ x, Y x ∂μ) - 2 * (∫ x, X x * Y x ∂μ)

theorem bounded_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hx : Measurable X) (hb : ∀ x, X x ∈ Set.Icc (0:ℝ) 1) : Integrable X μ :=
  .of_bound hx.aestronglyMeasurable 1
    (.of_forall fun x => (Real.norm_of_nonneg (hb x).1).trans_le (hb x).2)

theorem discord_eq (hx : Measurable X) (hy : Measurable Y)
    (hb : ∀ x, X x ∈ Set.Icc (0:ℝ) 1) (hc : ∀ x, Y x ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun x => X x + Y x - 2 * (X x * Y x)) μ ∧
      discord μ X Y = ∫ x, X x + Y x - 2 * (X x * Y x) ∂μ := by
  have h₁ := bounded_integrable μ hx hb
  have h₂ := bounded_integrable μ hy hc
  have h₃ : Integrable (fun x => X x * Y x) μ := h₁.mul_bdd hy.aestronglyMeasurable (c := 1)
    (.of_forall fun x => (Real.norm_of_nonneg (hc x).1).trans_le (hc x).2)
  have hs : Integrable (fun x => X x + Y x) μ := h₁.add h₂
  refine ⟨hs.sub (h₃.const_mul 2),?_⟩
  rw [integral_sub hs (h₃.const_mul 2),integral_add h₁ h₂,integral_const_mul]
  rfl

theorem loss_discord {X Y : Reading} (hx : Valid X) (hy : Valid Y) :
    loss vacuum X Y ≤ discord vacuum X Y := by
  obtain ⟨hi,he⟩ := discord_eq (μ := vacuum) hx.1 hy.1 hx.2 hy.2
  rw [he]
  refine integral_mono ((hx.gap hy).int vacuum) hi fun x => ?_
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_of_le_one_right (hx.2 x).1 (hy.2 x).2]
  linarith only [mul_le_of_le_one_left (hy.2 x).1 (hx.2 x).2]

theorem discord_event {Z : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hb : ∀ x, X x ∈ Set.Icc (0:ℝ) 1) (hc : ∀ x, Y x ∈ Set.Icc (0:ℝ) 1)
    (hz : Measurable Z) (he : ∀ x, Z x = 0 ∨ Z x = 1) :
    discord μ X Y ≤ (∫ x, |Z x - X x| ∂μ) + ∫ x, |Z x - Y x| ∂μ := by
  obtain ⟨hi,hu⟩ := discord_eq (μ := μ) hx hy hb hc
  have ht := bounded_integrable μ hz (fun x => by rcases he x with h|h <;> simp [h])
  have h₁ : Integrable (fun x => |Z x - X x|) μ := (ht.sub (bounded_integrable μ hx hb)).abs
  have h₂ : Integrable (fun x => |Z x - Y x|) μ := (ht.sub (bounded_integrable μ hy hc)).abs
  rw [hu,← integral_add h₁ h₂]
  refine integral_mono hi (h₁.add h₂) fun x => ?_
  change X x + Y x - 2 * (X x * Y x) ≤ |Z x - X x| + |Z x - Y x|
  rcases he x with h|h
  · rw [h,zero_sub,zero_sub,abs_neg,abs_neg,abs_of_nonneg (hb x).1,abs_of_nonneg (hc x).1]
    linarith only [mul_nonneg (hb x).1 (hc x).1]
  rw [h,abs_of_nonneg (sub_nonneg.mpr (hb x).2),abs_of_nonneg (sub_nonneg.mpr (hc x).2)]
  linarith only [mul_nonneg (sub_nonneg.mpr (hb x).2) (sub_nonneg.mpr (hc x).2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
