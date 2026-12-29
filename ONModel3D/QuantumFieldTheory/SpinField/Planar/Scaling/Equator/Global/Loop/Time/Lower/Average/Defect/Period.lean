module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Period.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Filter

/-! Remove the periods in the rectangular filter estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit block mem_block)
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open Duality (location)
open scoped Matrix.Norms.L2Operator

/-- Rectangular cancellation follows from the finite estimate on growing defect periods. -/
theorem Estimate.filter {ν : ProbabilityMeasure Config}
    (bound : Estimate) (hν : IsFreeBoundaryState betaChi ν) : Duality.FilterEstimate hν := by
  intro a b δ hδ H hH
  obtain ⟨J,_,K,hK,bound⟩ := bound H hH
  obtain ⟨s₀,hs₀,layout⟩ := eventually_layout a b hδ J K hK
  refine ⟨s₀,hs₀,?_⟩
  filter_upwards [layout] with κ hk K₀ hK₀
  obtain ⟨C,hC,hlayout⟩ := hk
  obtain ⟨M,hbound⟩ := bound C hC
  filter_upwards [hlayout M] with r hr m L hmr hrm hL B E hB hE T S hT hS p hp x y
  obtain ⟨g,fit⟩ := hr m hmr hrm B E hB hE
  obtain ⟨d,X,hX,rfl⟩ := hT
  obtain ⟨e,Y,hY,rfl⟩ := hS
  obtain ⟨A,hA,rfl⟩ := unit_matrix hK₀ X hX
  obtain ⟨D,hD,rfl⟩ := unit_matrix hK₀ Y hY
  have hs : (block d B).image Prod.fst ⊆ B := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    exact (mem_block.mp hq).1
  have ht : (block e E).image Prod.fst ⊆ E := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    exact (mem_block.mp hq).1
  have hdis : Disjoint (block d B) (block e E) := by
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    have hz₀ := hB z.1 (mem_block.mp hz).1
    have he₀ := hE z.1 (mem_block.mp hz').1 (location r z.1) hz₀
    exact (not_le_of_gt hδ) (by simpa only [dist_self] using he₀)
  have hlocal := hbound fit _ _ hs ht
  have htr := transfer g hν fit.depth_room (fit.depth_bound.trans hL) hdis A D hp
    (hlocal.mono fun j hj a' c ha' hc hi ho =>
      (hj a' c ha' hc hi ho).mono fun n hn hs' ht' => hn hs' ht' A D hA hD p hp) x y
  rw [Light.Edge.digit_smul,Light.Edge.digit_smul,scale_sample,map_smul,norm_smul,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg hK₀.le]
  refine (mul_le_mul_of_nonneg_left htr (mul_self_nonneg K₀)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect
