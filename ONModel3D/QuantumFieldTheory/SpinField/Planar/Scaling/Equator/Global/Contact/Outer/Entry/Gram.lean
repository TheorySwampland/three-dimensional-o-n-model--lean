module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Measured

/-! Conditional forecasts on the three exterior coordinates produce
the unnormalized finite Gram matrix on every pair of ring records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open MeasureTheory Matrix
open Recovery.Block.Variation (cell cells measurable_cell)

variable {Ω U V Z I J : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace Z] [MeasurableSingletonClass U] [MeasurableSingletonClass V]
    [MeasurableSingletonClass Z] [Fintype Z] {μ : Measure Ω} [IsFiniteMeasure μ]
    {r : Ω → U × V} {z : Ω → Z} {f : I × J → Ω → ℝ}
    {S : Matrix ((I × U) × (J × V)) Z ℝ}

def data (r : Ω → U × V) (z : Ω → Z) (μ : Measure Ω) (f g : Ω → ℝ) :=
  reading (MeasurableSpace.comap (fun x => (r x,z x)) inferInstance)
    (MeasurableSpace.comap r inferInstance) μ f g

theorem integral_gram (hr : Measurable r) (hz : Measurable z)
    (hf : ∀ i, MemLp (f i) 2 μ) (hS : ∀ ij k, 0 ≤ S ij k)
    (hs : ∀ (w : U × V) k (i : I × J),
      (∫ x in cell (fun y => (r y,z y)) (w,k), f i x ∂μ) =
        S ((i.1,w.1),(i.2,w.2)) k)
    (w : U × V) (i j : I × J) :
    (∫ x in cell r w, data r z μ (f i) (f j) x ∂μ) = Channel.labelGram S w i j := by
  let d (x : Ω) := (r x,z x)
  let h := overlap (μ[f i | MeasurableSpace.comap d inferInstance]) (μ[f j | MeasurableSpace.comap d inferInstance])
  have hi : Integrable h μ :=
    (mem_overlap ((hf i).condExp one_le_two) ((hf j).condExp one_le_two)).integrable one_le_two
  have hcell : MeasurableSet[MeasurableSpace.comap r inferInstance] (cell r w) :=
    ⟨{w}, measurableSet_singleton _, rfl⟩
  rw [data, reading, setIntegral_condExp hr.comap_le hi hcell, cells hz hi.integrableOn,
    Channel.labelGram, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : cell z k ∩ cell r w = cell d (w,k) := by
    ext x
    simp only [cell, d, Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.mk.injEq, and_comm]
  rw [Measure.restrict_restrict (measurable_cell hz k), he,
    cell_overlap (hr.prodMk hz) ((hf i).integrable one_le_two)
      ((hf j).integrable one_le_two), hs, hs,
    abs_of_nonneg (mul_nonneg (hS _ _) (hS _ _)), Real.sqrt_mul (hS _ _)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
