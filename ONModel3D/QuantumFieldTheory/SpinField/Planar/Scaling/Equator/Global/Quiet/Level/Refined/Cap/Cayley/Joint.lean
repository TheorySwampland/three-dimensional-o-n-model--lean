module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cayley.Radial
import Mathlib.Tactic.FunProp

/-! For a pair of compact future readings a common chart change
preserves any measurable joint integral. This applies both to
the covariance and to the exponential vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cayley

open Critical Critical.Interaction MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Selection.Letter.Packet.Field.Annulus (moveEquiv)
open Cap.Scalar (Test)
open Disk (centreTest centreTest_circle centreTest_good kelvinChange kelvin_pairs shiftKeeps
  scaleField scale_keeps recenter recenter_value)

variable {Q : FieldLaw 2} {c Δ s : ℝ} (d : Scalar.Law Q c Δ)
    (a b : Test Q c) (F : ℝ → ℝ → ℂ)

def joint (Q : FieldLaw 2) (c : ℝ) (F : ℝ → ℝ → ℂ) (f g : RealTest) :=
  ∫ w, F (Level.value c f w) (Level.value c g w) ∂Q.toMeasure

theorem joint_resize (hs : 0 < s) :
    joint Q c F (a.resize d.scales hs).f (b.resize d.scales hs).f = joint Q c F a.f b.f := by
  have ht := (scale_keeps d.scales hs).symm.preserving
  have he := ht.integral_comp (scaleField Δ hs).symm.measurableEmbedding
    (fun w => F (Level.value c a.f w) (Level.value c b.f w))
  refine Eq.trans ?_ he
  exact integral_congr_ae (.of_forall fun w =>
    congrArg₂ F (a.stretch_value hs Δ w) (b.stretch_value hs Δ w))

include d in
theorem joint_center (w : ℂ) (hs : 0 < s) (f g : RealTest) :
    joint Q c F (centreTest Δ w hs f) (centreTest Δ w hs g) = joint Q c F f g := by
  let L := (scaleField Δ hs).symm.trans (moveEquiv (planeLift w)).symm
  have hp : MeasurePreserving L Q.toMeasure Q.toMeasure :=
    (shiftKeeps d.conformal w).symm.preserving.comp (scale_keeps d.scales hs).symm.preserving
  refine Eq.trans ?_ (hp.integral_comp L.measurableEmbedding
    (fun z => F (Level.value c f z) (Level.value c g z)))
  exact integral_congr_ae (.of_forall fun z =>
    congrArg₂ F (recenter_value w hs Δ c f z).symm (recenter_value w hs Δ c g z).symm)

theorem joint_invert (hf : Measurable (Function.uncurry F)) :
    joint Q c F (transform d a).f (transform d b).f = joint Q c F a.f b.f := by
  rw [← joint_center d F pole positive,← joint_center d F pole positive a.f b.f]
  change joint Q c F (centreTest Δ pole positive (Disk.circleTest Δ pole positive a.f))
    (centreTest Δ pole positive (Disk.circleTest Δ pole positive b.f)) = _
  rw [centreTest_circle,centreTest_circle]
  have he := kelvin_pairs d.conformal d.plane (fun _ : Fin 2 => 0)
    ![centreTest Δ pole positive a.f,centreTest Δ pole positive b.f]
    (by
      intro i
      fin_cases i
      · exact centreTest_good Δ pole positive a.inside
      exact centreTest_good Δ pole positive b.inside)
    (fun t => F (c*t 0) (c*t 1)) (hf.comp (show Measurable (fun t : Fin 2 → ℝ => (c*t 0,c*t 1)) by fun_prop))
  exact he.integral.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cayley
