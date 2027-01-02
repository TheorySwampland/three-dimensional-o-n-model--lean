module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet.Map

/-! At the unit sphere the radial reflection and the Kelvin action agree on every local magnetic vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Inversion

open Critical MeasureTheory QFTInfra.Foundation Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex (Punctured invertObservation invertObservation_word good_within)
open Recovery.Layer.Match.Sphere (unit)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net
open Stress.Shear.Net.Window (Atom placed reflected radial raw)
open Radial (interior inward inward_single inward_inner)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

theorem interior_punctured : interior Q 0 unit ≤ Punctured s := by
  have hs : interior Q 0 unit =
      (Submodule.span ℝ (Set.range (placed s.regular.products Δ 0 unit))).topologicalClosure :=
    Window.placed_total s.regular s.moments Δ 0 unit
  rw [hs]
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro _ ⟨a,rfl⟩
  refine ⟨a.val,good_within ⟨a.val,a.property.1⟩,?_⟩
  exact congrArg (raw s.regular.products) (Block.place_id _ _)

def includeUnit : interior Q 0 unit →L[ℝ] Punctured s :=
  ⟨Submodule.inclusion (interior_punctured s),continuous_subtypeVal.subtype_mk _⟩

theorem kelvin_atom (a : Atom) (v : interior Q 0 unit)
    (hv : v.val = placed s.regular.products Δ 0 unit a) :
    (invertObservation s (includeUnit s v)).val = reflected s.regular.products Δ 0 unit a := by
  have he : (includeUnit s v).val = raw s.regular.products a.val :=
    hv.trans (congrArg (raw s.regular.products) (Block.place_id _ _))
  refine (invertObservation_word s _ a.property.1 he).trans ?_
  exact congrArg (raw s.regular.products) (Block.place_id _ _).symm

open Stress.Shear.Net.Packet in
theorem kelvin_inner (x y : interior Q 0 unit) :
    ⟪inward s 0 unit x,inward s 0 unit y⟫ =
      ⟪x.val,(invertObservation s (includeUnit s y)).val⟫ := by
  let f := placed s.regular.products Δ 0 unit
  have hs : interior Q 0 unit = (Submodule.span ℝ (Set.range f)).topologicalClosure :=
    Window.placed_total s.regular s.moments Δ 0 unit
  let V : Atom → interior Q 0 unit := fun i => ⟨f i,by
    rw [hs]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))⟩
  refine (inclusion_dense hs).induction_on (p := fun z =>
    ⟪inward s 0 unit x,inward s 0 unit z⟫ =
      ⟪x.val,(invertObservation s (includeUnit s z)).val⟫) y
    (isClosed_eq (by fun_prop) (by fun_prop)) fun p => ?_
  have he : inclusion hs p = ∑ i ∈ p.support, p i • V i := by
    apply Subtype.ext
    change Finsupp.linearCombination ℝ f p = _
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,Submodule.coe_sum,Submodule.coe_smul]
    rfl
  rw [he]
  simp only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul,inner_sum,real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kelvin_atom s i (V i) rfl,inward_single s _ _ (V i) i rfl,inward_inner]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Inversion
end
