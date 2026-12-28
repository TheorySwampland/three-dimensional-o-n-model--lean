module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet.Limit

/-! On integrable packets the cutoff construction agrees with the
ordinary Bochner integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet

open Filter MeasureTheory
open scoped Topology RealInnerProductSpace

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
  {f : X → E} {g : Y → E}

theorem value_eq [CompleteSpace E] (hf : Integrable f μ)
    (hm : StronglyMeasurable f) : value μ f = ∫ x, f x ∂μ := by
  apply tendsto_nhds_unique (approx_limit hm (gram_integrable hf hf))
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => (cut_integrable hm n).aestronglyMeasurable) hf.norm
  · intro n
    refine Eventually.of_forall fun x => ?_
    simp only [cut, Set.indicator]
    split_ifs <;> simp
  · exact Eventually.of_forall fun x => tendsto_const_nhds.congr'
      ((cut_eventually μ f x).mono fun _ he => he.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet
end
