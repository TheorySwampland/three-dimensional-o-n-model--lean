module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Charge

/-! Resample two disjoint magnetic tests with different wall radii. The translated supports can have different centers and shapes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict predict_depends predict_continuous)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Equator.Rigid (axialUnit axialUnit_exact)
open Magnetic.Word.Cube (Good)
open TreeJet.Replace (relocate)
open Survey (axis)
open Real
open StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open Critical.Interaction
open scoped Classical Topology

variable {ν : State} {hν : IsFreeBoundaryState betaChi ν} {C B η : ℝ}
    {x y : Site} {r n : ℕ} {F G X Y : Observable} {q : Spacing}

def product (ν : State) (x y : Site) (F G : Observable) :=
  ∫ σ, relocate x F σ * relocate y G σ ∂ν.toMeasure

theorem project_left (hν : IsFreeBoundaryState betaChi ν)
    (hd : Disjoint (StatisticalMechanics.move x (box r)) (StatisticalMechanics.move y (box n)))
    (hf : Continuous F) (hg : Continuous G) (hs : DependsOn G (box n : Set Site)) :
    product ν x y F G = product ν x y (predict r F) G := by
  have hw := TreeJet.Replace.full hν (StatisticalMechanics.move x (box (r-1)))
  exact hw.at_site (IsBoundedObservable.of_continuous hf)
    ((IsBoundedObservable.of_continuous hg).translate y)
    ((shift_dependsOn hs y).mono (fun _ hu hv => Finset.disjoint_left.mp hd hv hu))

theorem reverse (ν : State) (x y : Site) (F G : Observable) :
    product ν x y F G = product ν y x G F :=
  integral_congr_ae (.of_forall fun _ => mul_comm ..)

theorem project_both (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r)
    (hd : Disjoint (StatisticalMechanics.move x (box r)) (StatisticalMechanics.move y (box n)))
    (hf : Continuous F) (hf' : DependsOn F (box r : Set Site))
    (hg : Continuous G) (hg' : DependsOn G (box n : Set Site)) :
    product ν x y F G = product ν x y (predict r F) (predict n G) := by
  rw [project_left hν hd hf hg hg',reverse,
    project_left hν hd.symm hg (predict_continuous r hf) (predict_depends hr hf hf'),
    reverse]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
