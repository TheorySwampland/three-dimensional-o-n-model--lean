module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Gram

/-! An approximation measured in the original law controls the entries
of the finite quantum blocks. No estimate on inverse ring masses occurs. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open MeasureTheory Matrix
open Recovery.Block.Variation (cell cells measurable_cell integrable_select)

variable {Ω K : Type} [MeasurableSpace Ω] [MeasurableSpace K] [MeasurableSingletonClass K]
    [Fintype K] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem cell_error {r : Ω → K} {F : Ω → ℝ} (hr : Measurable r) (hf : Integrable F μ)
    (a g : K → ℝ) (ha : ∀ k, (∫ x in cell r k, F x ∂μ) = μ.real (cell r k) * a k) :
    (∑ k, μ.real (cell r k) * |a k - g k|) ≤ ∫ x, |F x - g (r x)| ∂μ := by
  have hg : Integrable (fun x => g (r x)) μ :=
    integrable_select hr (G := fun k _ => g k) (fun _ => integrable_const _)
  rw [cells hr (f := fun x => |F x - g (r x)|) (hf.sub hg).abs]
  apply Finset.sum_le_sum
  intro k _
  have he : (∫ x in cell r k, g (r x) ∂μ) = μ.real (cell r k) * g k := by
    rw [setIntegral_congr_fun (measurable_cell hr k)
      (show Set.EqOn (fun x => g (r x)) (fun _ => g k) (cell r k)
        from fun _ hx => congrArg g hx), setIntegral_const, smul_eq_mul]
  refine le_trans (le_of_eq ?_) (abs_integral_le_integral_abs (f := fun x => F x - g (r x)))
  rw [integral_sub hf.integrableOn hg.integrableOn, ha, he, ← mul_sub, abs_mul,
    abs_of_nonneg measureReal_nonneg]

variable {U V Z I J : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace Z]
    [MeasurableSingletonClass U] [MeasurableSingletonClass V] [MeasurableSingletonClass Z]
    [Fintype U] [Fintype V] [Fintype Z] [Fintype I] [Fintype J]
    {r : Ω → U × V} {z : Ω → Z} {f : I × J → Ω → ℝ}
    {S : Matrix ((I × U) × (J × V)) Z ℝ} {H : U × V → Matrix (I × J) (I × J) ℝ}

theorem gram_error (hr : Measurable r) (hz : Measurable z)
    (hf : ∀ i, MemLp (f i) 2 μ) (hS : ∀ ij k, 0 ≤ S ij k)
    (hs : ∀ (w : U × V) k (i : I × J),
      (∫ x in cell (fun y => (r y,z y)) (w,k), f i x ∂μ) =
        S ((i.1,w.1),(i.2,w.2)) k)
    (he : ∀ w, Channel.labelGram S w = μ.real (cell r w) • H w)
    (G : U × V → Matrix (I × J) (I × J) ℝ) :
    (∑ w, μ.real (cell r w) * ∑ i, ∑ j, |H w i j - G w i j|) ≤
      ∑ i, ∑ j, ∫ x, |data r z μ (f i) (f j) x - G (r x) i j| ∂μ := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  apply cell_error (F := data r z μ (f i) (f j)) hr
    ((mem_reading _ _ (hf i) (hf j)).integrable one_le_two)
    (fun w => H w i j) (fun w => G w i j)
  intro w
  rw [integral_gram hr hz hf hS hs, he, Matrix.smul_apply, smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
