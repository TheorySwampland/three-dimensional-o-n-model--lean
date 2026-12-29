module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Event.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Site
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Periodic event totals in ordinary and angled coordinates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate.Event

open StatisticalMechanics
open Cylinder.High (Torus)
open NonGaussian (betaChi)
open UniqueCFT.Entropy

variable {n : ℕ} {T m b : ℕ+}

theorem angledColumn_around (E : Event n) (hm : m.val ∣ T.val)
    (u : Torus T m b → Angular.Bits n) (t : ℤ) (z : Sweep.Site) :
    E.angledColumn (Tilt.around n T m b hm u) t z =
      Cycle.row u (t : ZMod T.val) (E.pose.reduce m b z) := by
  rw [Pose.reduce_apply]
  change u (-(ZMod.finEquiv T.val (Tilt.rowShift T (-t))),
    (↑(t+E.pose.atSite z 0) : ZMod m.val) +
      ZMod.castHom hm (ZMod m.val) (ZMod.finEquiv T.val (Tilt.rowShift T (-t))),
    ZMod.finEquiv b.val (Tilt.rowShift b (E.pose.atSite z 1))) = _
  apply congrArg u
  change _ = ((t : ZMod T.val), (E.pose.atSite z 0 : ZMod m.val), (E.pose.atSite z 1 : ZMod b.val))
  simp only [Tilt.rowShift, RingEquiv.apply_symm_apply, map_neg, map_intCast,
    Int.cast_neg, Int.cast_add, neg_neg, Prod.mk.injEq, true_and, and_true]
  abel

theorem angled_around (E : Event n) (hm : m.val ∣ T.val) (u : Torus T m b → Angular.Bits n) :
    E.angled (Tilt.around n T m b hm u) = E.value (Cycle.row u) := by
  have he (t : ℤ) : E.angledColumn (Tilt.around n T m b hm u) t =
      Cycle.row u (t : ZMod T.val) ∘ E.pose.reduce m b :=
    funext (E.angledColumn_around hm u t)
  simp only [angled, value, he, Int.cast_add, Int.cast_one]

/-- The same marked torus total can be evaluated by the ordinary or angled
transfer when the transverse period divides the time period. -/
theorem total_angled {I : Type*} (S : Finset I) (E : I → Event n)
    (hm : m.val ∣ T.val) :
    Plate.total (Flat.layer n m b) (fun x : ZMod T.val → Flat.Layer n m b =>
      ∏ i ∈ S, (E i).value x) =
      Plate.total (Tilt.halfMap n T b) (fun x : ZMod m.val → Tilt.Layer n T b =>
        ∏ i ∈ S, (E i).angled x) := by
  let e := (Equiv.curry (ZMod T.val) (Flat.Section m b) (Angular.Bits n)).symm.trans
    (Tilt.around n T m b hm)
  rw [Plate.total, Plate.total]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  let u : Torus T m b → Angular.Bits n := fun p => x p.1 p.2
  have hw := (Tilt.around_path n T m b hm u).symm
  rw [Complex.ofReal_prod] at hw
  change (∏ j, Flat.layer n m b (Cycle.row u j) (Cycle.row u (j+1))) *
    (∏ i ∈ S, (E i).value (Cycle.row u)) =
      (∏ j, Tilt.halfMap n T b (Tilt.around n T m b hm u j)
        (Tilt.around n T m b hm u (j+1))) * (∏ i ∈ S, (E i).angled (Tilt.around n T m b hm u))
  rw [hw]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ((E i).angled_around hm u).symm)

/-- Swap the two transverse coordinates while keeping the transfer axis. -/
def transverseSwap : (ZMod T.val → Flat.Layer n m b) ≃ (ZMod T.val → Flat.Layer n b m) :=
  Equiv.piCongrRight fun _ =>
    (Equiv.prodComm (ZMod m.val) (ZMod b.val)).arrowCongr (Equiv.refl (Angular.Bits n))

theorem transverseSwap_apply (x : ZMod T.val → Flat.Layer n m b)
    (t : ZMod T.val) (z : Flat.Section b m) :
    transverseSwap x t z = x t z.swap := rfl

theorem value_swap (E : Event n) (x : ZMod T.val → Flat.Layer n m b) :
    E.swap.value (transverseSwap x) = E.value x := by
  have he (t : ZMod T.val) : transverseSwap x t ∘ E.pose.swap.reduce b m =
      x t ∘ E.pose.reduce m b := by
    funext z
    simp [transverseSwap_apply, Pose.reduce_apply, Pose.atSite_swap]
  simp only [value, swap, he]

private theorem transverseSwap_weight (x : ZMod T.val → Flat.Layer n m b) :
    (∏ t, Flat.layer n m b (x t) (x (t+1))) =
      ∏ t, Flat.layer n b m (transverseSwap x t) (transverseSwap x (t+1)) := by
  let y := transverseSwap x
  change (∏ t, ((Kernel.transfer betaChi (Angular.canonical n) (·+(1,0)) (·+(0,1))
    (x t) (x (t+1)) : ℝ) : ℂ)) =
    ∏ t, ((Kernel.transfer betaChi (Angular.canonical n) (·+(1,0)) (·+(0,1))
      (y t) (y (t+1)) : ℝ) : ℂ)
  simp only [← Complex.ofReal_prod, Cycle.transfer_path]
  apply congrArg Complex.ofReal
  rw [Fintype.card_congr (transverseSwap (n := n) (T := T) (m := m) (b := b))]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  refine Fintype.prod_equiv (Equiv.prodComm (ZMod m.val) (ZMod b.val)) _ _ fun ⟨i,j⟩ => ?_
  simp only [y, transverseSwap_apply, Equiv.prodComm_apply, Prod.mk_add_mk, add_zero, Prod.swap_prod_mk]
  ring

/-- Swapping both transverse periods and the placements of the events
leaves their marked periodic total unchanged. -/
theorem total_swap {I : Type*} (S : Finset I) (E : I → Event n) :
    Plate.total (Flat.layer n m b) (fun x : ZMod T.val → Flat.Layer n m b =>
      ∏ i ∈ S, (E i).value x) =
      Plate.total (Flat.layer n b m) (fun x : ZMod T.val → Flat.Layer n b m =>
        ∏ i ∈ S, (E i).swap.value x) := by
  rw [Plate.total, Plate.total]
  refine Fintype.sum_equiv transverseSwap _ _ fun x => ?_
  rw [transverseSwap_weight x]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ((E i).value_swap x).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate.Event
end
