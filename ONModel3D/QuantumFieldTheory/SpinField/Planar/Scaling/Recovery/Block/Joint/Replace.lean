module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Replace.Separate

/-! Pair one distant observation with any finite family of regional
readings. At each step the distant observation and all the other
regions enter the opposite observation field together. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Replace

open MeasureTheory Filter Finset

variable {Ω I : Type} [Fintype I] {A U D : I → MeasurableSpace Ω}
    {B : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : I → Ω → ℝ} {Y : Ω → ℝ} {η : ℝ}

theorem bound (ha : ∀ i, A i ≤ m) (hb : B ≤ m) (hu : ∀ i, U i ≤ A i)
    (hf : ∀ i, Measurable[A i] (f i)) (hF : ∀ i x, f i x ∈ Set.Icc (0:ℝ) 1)
    (hy : Measurable[B] Y) (hY : ∀ x, Y x ∈ Set.Icc (0:ℝ) 1)
    (he : 0 < η) (h : ∀ i (g : Ω → ℝ), Measurable[B ⊔ ⨆ j, ⨆ (_ : j ≠ i), A j] g →
      (∀ x, g x ∈ Set.Icc (0:ℝ) 1) →
      (∫ x, ((μ[g | A i]) x - (μ[g | U i]) x)^2 ∂μ) < η^2) :
    |(∫ x, Y x * ∏ i, f i x ∂μ) - ∫ x, Y x * ∏ i, (μ[f i | U i]) x ∂μ| ≤
      Fintype.card I * η := by
  let D (i : I) := B ⊔ ⨆ j, ⨆ (_ : j ≠ i), A j
  have hd (i) : D i ≤ m := sup_le hb (iSup_le fun j => iSup_le fun _ => ha j)
  have hc (i j) (hji : j ≠ i) : A j ≤ D i :=
    le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le hji le_rfl))
  exact separate ha hd hc hu hf hF (fun _ => hy.mono le_sup_left le_rfl) hY he h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Replace
