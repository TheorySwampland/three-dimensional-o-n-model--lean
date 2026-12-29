module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison.Margin.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Traces
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabTrace

/-! The actual heated law has two-component time-zero traces with real representatives in the zero record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Critical.Interaction Filter MeasureTheory
open Critical.Rotation (Plane)
open Equator.Rigid (line)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin (fieldLeg mem_planeSpace_of_slab_limit slabTest slab_trace_real)
open Recovery.Plane (space)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open scoped ContDiff InnerProductSpace Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2} {η c C : ℝ}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S) (hline : Strict (line Q) η) (hm : RepresentsMoments Q M)

include hS hg hη hc hC hQ hline in
private theorem slab_trace_exists {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ Y : space Q, Tendsto (fun n => fieldLeg hm (slabTest n hf hfc)) atTop (𝓝 Y.val) := by
  let v (n : ℕ) := fieldLeg hm (slabTest n hf hfc)
  have ht := planePair_slab_limit hS hg hη hc hC hQ hline hf.continuous hf.continuous hfc hfc 0
  have hv : CauchySeq v := by
    apply Margin.cauchy_of_inner_limit
    refine ht.congr fun nm => ?_
    change _ = (⟪v nm.1,v nm.2⟫_ℂ).re
    rw [show ⟪v nm.1,v nm.2⟫_ℂ = _ from
      fieldLeg_slab_pair hS hg hη hc hC hQ hline hm hf hfc hf hfc nm.1 nm.2, Complex.ofReal_re]
    simp only [zero_add]
  obtain ⟨Y,hY⟩ := cauchySeq_tendsto_of_complete hv
  exact ⟨⟨Y,mem_planeSpace_of_slab_limit hm hf hfc hY⟩,hY⟩

include hS hg hη hc hC hQ hline in
theorem slab_trace (i : Fin (2 : ℕ+)) {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ (Y : space Q) (X : Field 2 → ℝ), Measurable[zeroRecord] X ∧
      (⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ)) ∧
      Tendsto (fun n => Margin.Color.fieldLeg hm i (slabTest n hf hfc)) atTop (𝓝 Y.val) := by
  obtain ⟨Y,hY⟩ := slab_trace_exists hS hg hη hc hC hQ hline hm hf hfc
  obtain ⟨X,hX,hR⟩ := slab_trace_real hm hf hfc hY
  have ho : OrthogonalLaw Q := by
    obtain ⟨_,_,_,h⟩ := hQ
    exact h.orthogonal hS
  obtain ⟨Z,hZ,hM,hV⟩ := Margin.Color.trace_rotate hm ho i hf hfc hY hX.measurable hR
  exact ⟨Z,_,hM,hV,hZ⟩

include hS hg hη hc hC hQ hline in
theorem traces : Nonempty (Probe.Traces hm) := by
  choose Y X hX hx hY using fun (i : Fin 2) n y => slab_trace hS hg hη hc hC hQ hline hm i
    (Transfer.chartSmooth n y) (Transfer.chartCompact n y)
  exact ⟨⟨Y,X,hX,hx,hY⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
end
