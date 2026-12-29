module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Color

/-! Each physical tensor entry is invariant under the two internal reflections. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation Stress
open QFTInfra.Field.CorrelationFunction
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Radial
open Selection.Letter.Packet.Field.Annulus.Symmetry (pull)
open Stress.Shear.Net.Law
open Stress.Fixed.Construction.Mesh

variable {Q : FieldLaw 2} {Δ : ℝ} {N : MomentFamily 2} {J : JointDistribution 2 (Fin 2)}
    (s : System Q Δ) (hw : Reconstructs (normalizedLaw Q) N J)
    (hd : Scales (normalizedLaw Q) Δ)
    (ho : OrthogonalLaw (normalizedLaw Q))
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    {M : ℝ} (hM : 1 ≤ M) (a : Spacing)

include hw hd hM in
theorem tensor_color (d : Fin 2) (i j : Fin 3) :
    let X := tensor (normalizedLaw Q) W H k hk M Δ a 0
    pull s ho (Interior.color d) (X i j) = X i j := by
  intro X
  let D := Sensor.table W H k hk M Δ a 0
  have he := Sensor.design W H k hk a 0 hM s.regular hw hd
  obtain ⟨_,hp⟩ := he.affine_plan (Grid.entry i j)
  have ht (z : Grid.Net.Public H) (ω : Field 2) :
      (D z).rootRead (normalizedLaw Q) M (affine D (Grid.entry i j) z)
        (Selection.Meet.Restart.Tagged.Omit.transform (Interior.color d) ω) =
      (D z).rootRead (normalizedLaw Q) M (affine D (Grid.entry i j) z) ω := by
    dsimp only [D,Sensor.table]
    apply color_root s ho d
  have hr := plan_map (τ := MeasurableEquiv.refl _) hp hp s.regular
    (MeasurePreserving.id (Grid.Net.law H).toMeasure)
    (transform_ae s.normalized ho (Interior.color d)) ht (Sensor.intensity k a)
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
