module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt.Around
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Split
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring

/-! The marked thermal torus can be read in either direction.
After a diagonal cut, a joint shift acts on one of two path factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Plate (Event total diagonal east)
open Light.Slab.Tilt (Layer)
open StatisticalMechanics.Cylinder.High (Torus)

variable (β : Length.Band) {n : ℕ} {T m b : ℕ+}

theorem angled_around (E : Event n) (hm : m.val ∣ T.val) (u : Torus T m b → Angular.Bits n) :
    angled β E (Tilt.around n T m b hm u) = value β E (Cycle.row u) := by
  have he (t : ℤ) : E.angledColumn (Tilt.around n T m b hm u) t =
      Cycle.row u (t : ZMod T.val) ∘ E.pose.reduce m b :=
    funext (E.angledColumn_around hm u t)
  simp only [angled, value, he, Int.cast_add, Int.cast_one]

/-- The same marked torus total can be evaluated by the ordinary or angled
transfer when the transverse period divides the time period. -/
theorem total_angled {I : Type*} (S : Finset I) (E : I → Event n)
    (hm : m.val ∣ T.val) :
    total (Strip.Flat.layer β n m b) (fun x : ZMod T.val → Flat.Layer n m b =>
      ∏ i ∈ S, value β (E i) x) =
      total (Strip.Tilt.halfMap β n T b) (fun x : ZMod m.val → Tilt.Layer n T b =>
        ∏ i ∈ S, angled β (E i) x) := by
  let e := (Equiv.curry (ZMod T.val) (Flat.Section m b) (Angular.Bits n)).symm.trans
    (Tilt.around n T m b hm)
  rw [total, total]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  let u : Torus T m b → Angular.Bits n := fun p => x p.1 p.2
  have hw := (Strip.Tilt.around_path β n T m b hm u).symm
  rw [Complex.ofReal_prod] at hw
  change (∏ j, Strip.Flat.layer β n m b (Cycle.row u j) (Cycle.row u (j+1))) *
    (∏ i ∈ S, value β (E i) (Cycle.row u)) =
      (∏ j, Strip.Tilt.halfMap β n T b (Tilt.around n T m b hm u j)
        (Tilt.around n T m b hm u (j+1))) * (∏ i ∈ S, angled β (E i) (Tilt.around n T m b hm u))
  rw [hw]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => (angled_around β (E i) hm u).symm)

variable {I : Type*}

def average (T m b : ℕ+) (S : Finset I) (E : I → Event n) : ℂ :=
  (Real.exp (-reference β T m b):ℂ) * total (Strip.Flat.layer β n m b)
    (fun x : ZMod T.val → Flat.Layer n m b => ∏ i ∈ S, value β (E i) x)

theorem average_swap (T m b : ℕ+) (S : Finset I) (E : I → Event n) :
    average β T m b S E = average β T b m S (fun i => (E i).swap) := by
  have he : reference β T m b = reference β T b m := by unfold reference; ring
  rw [average,average,he,total_swap]

/-- Each group of insertions contributes one function on angled paths. -/
def angledProduct (T m b : ℕ+) (S : Finset I) (E : I → Event n)
    (x : ZMod m.val → Layer n T b) : ℂ :=
  ∏ i ∈ S, angled β (E i) x

theorem split_angled [Fintype I] [DecidableEq I] (hm : m.val ∣ T.val) (E : I → Event n) (S : Finset I) (u : ℤ) :
    average β T m b Finset.univ (east E S u) =
      (Real.exp (-reference β T m b) : ℂ) * total (Strip.Tilt.halfMap β n T b)
        (((angledProduct β T m b S E) ∘ diagonal u) * angledProduct β T m b Sᶜ E) := by
  rw [average,total_angled β _ _ hm]
  apply congrArg (_ * ·)
  apply congrArg (total _)
  funext x
  rw [← Finset.prod_mul_prod_compl S,Pi.mul_apply,Function.comp_apply,angledProduct,angledProduct]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => ?_)
    (Finset.prod_congr rfl fun i hi => ?_)
  · rw [east,ite_eq_left hi,angled_diagonal]
  · rw [east,ite_eq_right (Finset.mem_compl.mp hi)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate
end
