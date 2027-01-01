module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Cylinder.Observation

/-! Use a common dilation at the actual pattern radius for all field views. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open MeasureTheory Critical Reference Network Network.Flow Finset
open Critical (Spacing)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic.Initial.Window (View encoded integrate)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Stress.Multiple.Expansion.Window (placeTest placeTest_apply Block)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Slot (Mass)
open scoped Classical
variable {κ A : Type} {F : Frame κ} {u d : ℝ} {μ : FieldLaw 2} (hμ : Stress.ConformalLaw μ d)
    (hA : 1 ≤ F.protect) (hp : 0 < u) (hu : u < 1/2) (θ : Wide) (o : F.Tables)
open Stress

def inverse (a : Spacing) : Spacing := ⟨a.val⁻¹,inv_pos.mpr a.property⟩

def magnify (d : ℝ) (a : Spacing) (ω : Field 2) :=
  (a.val^(d-3)) • (ω.comp (Dilation.pull (inverse a)))

include hμ in
theorem magnify_preserving (a : Spacing) :
    MeasurePreserving (magnify d a) μ.toMeasure μ.toMeasure := by
  let R := fun ω : Field 2 => ω.comp (Dilation.pull (inverse a))
  let T := fun ω : Field 2 => (a.val^(d-3)) • ω
  let S := fun ω : Field 2 => ((inverse a).val^(d-3)) • ω
  have ht : Measurable T := (continuous_const_smul _).measurable
  have hs : Measurable S := (continuous_const_smul _).measurable
  have hr : Measurable R := ((Dilation.pull (inverse a)).precomp ℝ).continuous.measurable
  have he : μ.toMeasure.map R = μ.toMeasure.map S :=
    congrArg ProbabilityMeasure.toMeasure (Meet.Restart.scales hμ (inverse a))
  have hi : T ∘ S = id := by
    funext ω
    change (a.val^(d-3)) • ((a.val⁻¹)^(d-3) • ω) = ω
    rw [smul_smul,Real.inv_rpow a.property.le,mul_inv_cancel₀
      (Real.rpow_pos_of_pos a.property (d-3)).ne',one_smul]
  refine ⟨ht.comp hr,?_⟩
  change μ.toMeasure.map (T ∘ R) = _
  rw [← Measure.map_map ht hr,he,Measure.map_map ht hs,hi,Measure.map_id]

theorem magnify_view (a : Spacing) (i : Site) (j : Fin 2) (f : RealTest) (ω : Field 2) :
    (magnify d a ω).comp (Reference.translate i) (componentTest j f) =
      ω (componentTest j (placeTest d a (a.val • embed i) f)) := by
  change (a.val^(d-3)) • ω (Dilation.pull (inverse a) (Reference.translate i (componentTest j f))) = _
  rw [← map_smul]
  refine congrArg ω (SchwartzMap.ext fun x => ?_)
  change (a.val^(d-3)) • componentTest (N := 2) j f (a.val⁻¹ • x - embed i) = _
  have hd : (Dilation.space a).symm (x - a.val • embed i) = a.val⁻¹ • x - embed i := by
    change a.val⁻¹ • (x - a.val • embed i) = _
    rw [smul_sub,inv_smul_smul₀ a.property.ne']
  rw [componentTest_apply (N := 2) j,componentTest_apply (N := 2) j,placeTest_apply,hd,mul_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
