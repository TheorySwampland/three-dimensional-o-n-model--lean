module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Law

/-! Read every pattern by dilating the complete configuration just once and translating each letter. -/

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

variable [Fintype A] (T : Reader A)

include hμ in
theorem pattern_view (V : Finset Site) (i : Fin V.card) :
    View μ d ((Cylinder.layout F V hp hu).scale i) ((Cylinder.layout F V hp hu).center i)
      (fun ω => (magnify d (Cylinder.unit F V hp) ω).comp
        (Reference.translate (V.equivFin.symm i).val)) :=
  ⟨(Meet.Restart.preserving hμ _).comp (magnify_preserving hμ _),
    fun j f ω => magnify_view _ _ j f ω⟩

variable [MeasurableSpace A] [MeasurableSingletonClass A]

include hμ in
theorem pattern {Y : A → Mass F u}
    (hy : Measures θ hA hu (Cylinder.read hA hu θ o (F.slice o θ.width))
      d μ Y T vacant.value) (t : Letter.Pattern A) :
    Cylinder.read hA hu θ o (F.slice o θ.width) (Cylinder.alphabet hA hp hu θ Y t) =
      Letter.frequency (T.sensor.draw μ) t := by
  let V := t.1
  let a := Cylinder.unit F V hp
  let g := fun ω => ∏ i : ↥V, (T.sensor.read ω i.val).mass (t.2 i)
  have hm : Measurable g := Finset.measurable_prod _ fun i _ => T.sensor.measurable i.val (t.2 i)
  have hd := magnify_preserving hμ a
  have he : (∫ ω, g (magnify d a ω) ∂μ.toMeasure) = ∫ ω, g ω ∂μ.toMeasure :=
    (integral_map hd.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
      (congrArg (fun ρ => ∫ ω, g ω ∂ρ) hd.map_eq)
  rw [Letter.frequency,Reference.Sensor.draw_entries,← he]
  refine (hy _ (Cylinder.layout F V hp hu) _ (pattern_view (F := F) hμ hp hu V)
    (fun i => t.2 (V.equivFin.symm i))).trans ?_
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [vacant_value,mul_one]
  exact Fintype.prod_equiv V.equivFin.symm _ _ fun _ => rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
