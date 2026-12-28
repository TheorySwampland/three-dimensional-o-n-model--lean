module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Replace.One

/-! All other factors remain measurable for the opposite record. Each
may already have been replaced by its own bounded prediction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Replace

open MeasureTheory Filter Finset

variable {Ω I : Type} [Fintype I] {A U D : I → MeasurableSpace Ω}
    {B : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : I → Ω → ℝ} {Y : Ω → ℝ} {η : ℝ}

theorem replace_one [DecidableEq I] (i : I) (ha : A i ≤ m) (hd : D i ≤ m)
    (hc : ∀ j, j ≠ i → A j ≤ D i) (hu : U i ≤ A i)
    (hf : Measurable[A i] (f i)) (hF : ∀ x, f i x ∈ Set.Icc (0:ℝ) 1)
    (hy : Measurable[D i] Y) (hY : ∀ x, Y x ∈ Set.Icc (0:ℝ) 1)
    (he : 0 < η) (h : ∀ g : Ω → ℝ, Measurable[D i] g →
      (∀ x, g x ∈ Set.Icc (0:ℝ) 1) →
      (∫ x, ((μ[g | A i]) x - (μ[g | U i]) x)^2 ∂μ) < η^2)
    {p : I → Ω → ℝ} (hm : ∀ j, Measurable[A j] (p j))
    (hp : ∀ j x, p j x ∈ Set.Icc (0:ℝ) 1) :
    let g := fun x => Y x * ∏ j ∈ univ.erase i, p j x
    |(∫ x, g x * f i x ∂μ) - ∫ x, g x * version μ (U i) (f i) x ∂μ| ≤ η := by
  intro g
  have hg : Measurable[D i] g := hy.mul (Finset.measurable_fun_prod _ fun j hj =>
    (hm j).mono (hc j (mem_erase.mp hj).1) le_rfl)
  have hG (x) : g x ∈ Set.Icc (0:ℝ) 1 := by
    have h₀ := Finset.prod_nonneg (s := univ.erase i) (f := fun j => p j x)
      (fun j _ => (hp j x).1)
    have h₁ := Finset.prod_le_one₀ (s := univ.erase i) (f := fun j => p j x)
      (fun j _ => (hp j x).1) (fun j _ => (hp j x).2)
    exact ⟨mul_nonneg (hY x).1 h₀,(mul_le_of_le_one_left h₀ (hY x).2).trans h₁⟩
  exact one ha hu hf hF (hg.mono hd le_rfl) hG he (h g hg hG)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Replace
