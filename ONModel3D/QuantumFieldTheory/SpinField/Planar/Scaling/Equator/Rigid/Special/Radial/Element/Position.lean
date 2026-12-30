module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Continuity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Moving the central table to the requested spatial point leaves the
two plane words at the negative and positive time depths. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical NonGaussian QFTInfra.Foundation
open Critical.Rotation (Plane)
open Axis.Margin.PlaneWord (coordinates coordinates_apply)
open Axis.Reading (place_tail)
open NonGaussian.Harmonic.Spectrum (place_time)
open QFTInfra.OsterwalderSchraderAxiom renaming timeReflection → reverseTime

variable {m n : ℕ} {s : Fin m → ℝ} {d : Fin n → ℝ} {a b : ℝ}

theorem Y_injective (hs : ∀ i, 0 ≤ s i) (hi : Function.Injective s)
    (ht : ∀ i, 0 ≤ d i) (hj : Function.Injective d) (h : 0 < a+b) (y : Fin (m+n) → Plane) :
    Function.Injective (Y s d a b y) := by
  have hu : Function.Injective (Fin.append (fun i => -(a+s i)) (fun i => b+d i)) := by
    refine Fin.append_injective_iff.mpr ⟨fun _ _ he => hi (add_left_cancel (neg_injective he)),
      fun _ _ he => hj (add_left_cancel he), ?_⟩
    intro i j he
    linarith [hs i, ht j]
  intro i j he
  apply hu
  simpa only [Y, place_time] using congrFun he 0

theorem Y_away (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ d i)
    (ha : 0 < a) (hb : 0 < b) (z : ℂ) (y : Fin (m+n) → Plane) (i : Fin (m+n)) :
    Y s d a b y i ≠ planePoint z := by
  intro he
  have ht' := congrFun he 0
  have hp : planePoint z 0 = 0 := rfl
  cases i using Fin.addCases with
  | left i =>
    simp only [Y, place_time, Fin.append_left, hp] at ht'
    linarith [hs i]
  | right i =>
    simp only [Y, place_time, Fin.append_right, hp] at ht'
    linarith [ht i]

theorem continuous_Y (s : Fin m → ℝ) (d : Fin n → ℝ) (a b : ℝ) : Continuous (Y s d a b) :=
  continuous_pi fun i => Axis.Reading.event.symm.continuous.comp
    (continuous_const.prodMk (continuous_apply i))

private theorem place_coord (r : ℝ) (x : Plane) : Axis.Reading.event.symm (r,x) = NonGaussian.Harmonic.Spectrum.place r x := rfl

private theorem clock_tail (a : ℝ) (i : Fin 2) : clockPoint a i.succ = 0 := by
  simp [clockPoint, QFTInfra.CFT.axis]

private theorem plane_neg (z : ℂ) : planePoint (-z) = -planePoint z := by
  funext i
  fin_cases i <;> simp [planePoint]

theorem centered_marks (s : Fin m → ℝ) (d : Fin n → ℝ) (a b : ℝ) (z : ℂ) (y : Fin (m+n) → Plane) :
    (fun i => marks m n z a b (coordinates (m+n) (Fin.append s d,y)) i + (planePoint z - clockPoint a)) =
      Y s d a b y := by
  have hp : planePoint z 0 = 0 := rfl
  funext i j
  cases i using Fin.addCases <;> cases j using Fin.cases <;>
    simp only [marks, Y, Fin.append_left, Fin.append_right, Pi.add_apply, Pi.sub_apply, reverseTime,
      Fin.succ_ne_zero, ite_false, ite_true, plane_neg, Pi.neg_apply, hp, clockPoint_zero, clock_tail,
      coordinates_apply, place_coord, place_time, place_tail] <;> ring

theorem shift_Y (s : Fin m → ℝ) (d : Fin n → ℝ) (a b c e : ℝ) (y : Fin (m+n) → Plane) :
    Y (fun i => c+s i) (fun i => e+d i) a b y = Y s d (c+a) (e+b) y := by
  funext i
  cases i using Fin.addCases <;> simp only [Y, Fin.append_left, Fin.append_right] <;>
    congr 1 <;> ring

theorem move_Y (s : Fin m → ℝ) (d : Fin n → ℝ) {a b c e : ℝ} (h : a+b = c+e)
    (y : Fin (m+n) → Plane) :
    (fun i => Y s d a b y i + clockPoint (a-c)) = Y s d c e y := by
  funext i j
  cases i using Fin.addCases <;> cases j using Fin.cases <;>
    simp only [Y, Fin.append_left, Fin.append_right, Pi.add_apply, clockPoint_zero, clock_tail,
      place_time, place_tail, add_zero] <;> linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
