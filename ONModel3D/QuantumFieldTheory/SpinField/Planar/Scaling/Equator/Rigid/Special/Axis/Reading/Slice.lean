module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Damping
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary.Analytic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! On the ordered Euclidean segment the physical pair equals the
Fourier–Laplace kernel of the very same joint spectrum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading

open Critical Critical.Interaction Collision Complex MeasureTheory NonGaussian Boundary
open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTInfra.OsterwalderSchraderAxiom
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law place place_time)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {σ : Measure EnergyPoint} {ε : ℝ}

theorem pair_difference (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) {x y : Point 2} (hxy : x ≠ y) :
    Magnetic.kernel Q 2 ![0,0] ![x,y] = spatial Q (y - x) := by
  rw [spatial,Rigid.radial hν hS hp hQ hxy,
    Rigid.radial hν hS hp hQ (sub_ne_zero.mpr hxy.symm),sub_zero,← neg_sub x y]
  simp only [radius,Pi.neg_apply,neg_sq]

theorem slice_difference (X : Config 2 2) (ε t : ℝ) :
    slice X ε t 1 - slice X ε t 0 =
      place (ε + t * (X 1 0 - X 0 0)) ((event (X 1)).2 - (event (X 0)).2) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [place_time]
    simp [slice,direction]
    ring
  · rw [place_tail]
    simp [slice,event_apply,tail]

theorem formula {F : ComplexConfig 2 2 → ℂ}
    (hF : DifferentiableOn ℂ F (forwardTube 2 2))
    (hs : Set.EqOn (fun X => F (wickRotate X))
      (fun X => (Magnetic.kernel Q 2 ![0,0] X : ℂ)) (orderedPositiveTimeRegion 2 2))
    (hk : ∀ x y : Point 2, x ≠ y → Magnetic.kernel Q 2 ![0,0] ![x,y] = spatial Q (y - x))
    (h : Law (spatial Q) σ) (X : Config 2 2) (he : 0 < ε) :
    F (approach X direction ε) =
      delay σ ((event (X 1)).2 - (event (X 0)).2)
        ((ε : ℂ) + -I * ((X 1 0 - X 0 0 : ℝ) : ℂ)) := by
  let G := F ∘ path X ε
  let H := fun w => delay σ ((event (X 1)).2 - (event (X 0)).2)
    ((ε : ℂ) + w * ((X 1 0 - X 0 0 : ℝ) : ℂ))
  have hG : DifferentiableOn ℂ G (domain X ε) :=
    hF.comp (path_diff X ε).differentiableOn fun _ hz => path_forward hz
  have hH : DifferentiableOn ℂ H (domain X ε) := by
    intro z hz
    have hf : DifferentiableAt ℂ (fun w : ℂ =>
        (ε : ℂ) + w * ((X 1 0 - X 0 0 : ℝ) : ℂ)) z := by fun_prop
    exact ((delay_diff (d := (ε : ℂ) + z * ((X 1 0 - X 0 0 : ℝ) : ℂ))
      h _ (by simpa using hz.2)).comp z hf).differentiableWithinAt
  have hl (t : ℝ) (ht : (t : ℂ) ∈ domain X ε) : G t = H t := by
    have ho : slice X ε t ∈ orderedPositiveTimeRegion 2 2 := slice_ordered ht
    have hn : slice X ε t 0 ≠ slice X ε t 1 := fun he =>
      ((ho 0).2 1 (by decide)).ne (congrFun he 0)
    have hx : slice X ε t = ![slice X ε t 0,slice X ε t 1] := by
      funext i
      fin_cases i <;> rfl
    have heq := hs ho
    dsimp only at heq
    have hh := (congrArg (Magnetic.kernel Q 2 ![0,0]) hx).trans (hk _ _ hn)
    have hw := delay_real h ((event (X 1)).2 - (event (X 0)).2)
      (show 0 < ε + t * (X 1 0 - X 0 0) from ht.2)
    rw [ofReal_add,ofReal_mul] at hw
    unfold G H
    rw [Function.comp_apply,path_wick,heq,hh,slice_difference,hw]
  have hend := Boundary.continue_real he hG hH hl
  simpa only [G,H,Function.comp_apply,path_end] using hend

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading
