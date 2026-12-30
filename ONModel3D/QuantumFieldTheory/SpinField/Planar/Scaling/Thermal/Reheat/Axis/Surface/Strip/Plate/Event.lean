module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Axis
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Site
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer
import Mathlib.Tactic.Ring

/-! Reorient marked thermal events by exchanging transverse axes
and by using a transverse coordinate for the transfer direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate

open UniqueCFT.Entropy
open Equator.Loop.Time
open Light.Slab
open Light.Slab.Plate (Event)
open Light.Slab.Plate.Event (move swap angledColumn_diagonal transverseSwap transverseSwap_apply)
open Light.Slab.Flat (Layer Section swapSite swapPath swapPath_apply)

variable (β : Length.Band) {n : ℕ}

section

variable (E : Event n)

/-- Read the event on the appropriate consecutive ordinary layers. -/
def value {T m b : ℕ+} (x : ZMod T.val → Flat.Layer n m b) : ℂ :=
  let u := x (E.time : ZMod T.val) ∘ E.pose.reduce m b
  let v := x ((E.time : ZMod T.val)+1) ∘ E.pose.reduce m b
  if E.rev then read β E.probe v u else read β E.probe u v

/-- Read both time sections of the event in angled coordinates. -/
def angled {T m b : ℕ+} (x : ZMod m.val → Tilt.Layer n T b) : ℂ :=
  let u := E.angledColumn x E.time
  let v := E.angledColumn x (E.time+1)
  if E.rev then read β E.probe v u else read β E.probe u v

theorem value_advance {T m b : ℕ+} (x : ZMod T.val → Flat.Layer n m b) (u : ℤ) :
    value β E (Light.Slab.Plate.advance u x) = value β (E.move u 0 0) x := by
  have hzero : ![(0 : ℤ), 0] = (0 : Sweep.Site) := by
    funext j
    fin_cases j <;> rfl
  have hpose : E.pose.move ![(0 : ℤ), 0] = E.pose := by
    rw [hzero]
    simp [Light.Slab.Plate.Pose.move]
  simp [value, move, hpose, Light.Slab.Plate.advance, add_assoc, add_comm]

theorem angled_diagonal {T m b : ℕ+} (x : ZMod m.val → Tilt.Layer n T b) (u : ℤ) :
    angled β E (Light.Slab.Plate.diagonal u x) = angled β (E.move u u 0) x := by
  simp only [angled, angledColumn_diagonal, move]
  rw [add_right_comm E.time 1 u]
  rfl

end

variable {T m b : ℕ+}

theorem value_swap (E : Event n) (x : ZMod T.val → Flat.Layer n m b) :
    value β E.swap (transverseSwap x) = value β E x := by
  have he (t : ZMod T.val) : transverseSwap x t ∘ E.pose.swap.reduce b m =
      x t ∘ E.pose.reduce m b := by
    funext z
    simp [transverseSwap_apply, Light.Slab.Plate.Pose.reduce_apply, Light.Slab.Plate.Pose.atSite_swap]
  simp only [value, swap, he]

private theorem transverseSwap_weight (x : ZMod T.val → Flat.Layer n m b) :
    (∏ t, Strip.Flat.layer β n m b (x t) (x (t+1))) =
      ∏ t, Strip.Flat.layer β n b m (transverseSwap x t) (transverseSwap x (t+1)) := by
  let y := transverseSwap x
  change (∏ t, ((Kernel.transfer (β : ℝ) (Angular.canonical n) (·+(1,0)) (·+(0,1))
    (x t) (x (t+1)) : ℝ) : ℂ)) =
    ∏ t, ((Kernel.transfer (β : ℝ) (Angular.canonical n) (·+(1,0)) (·+(0,1))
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
    Light.Slab.Plate.total (Strip.Flat.layer β n m b) (fun x : ZMod T.val → Flat.Layer n m b =>
      ∏ i ∈ S, value β (E i) x) =
      Light.Slab.Plate.total (Strip.Flat.layer β n b m) (fun x : ZMod T.val → Flat.Layer n b m =>
        ∏ i ∈ S, value β (E i).swap x) := by
  rw [Light.Slab.Plate.total, Light.Slab.Plate.total]
  refine Fintype.sum_equiv transverseSwap _ _ fun x => ?_
  rw [transverseSwap_weight β x]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => (value_swap β (E i) x).symm)

variable {H B d : ℕ+}

/-- The closed path weight of an individual field is independent of which of
the first two axes is used for the transfer. -/
theorem swapPath_weight (x : ZMod H.val → Layer n B d) :
    (∏ t, Strip.Flat.layer β n B d (x t) (x (t+1))) =
      ∏ c, Strip.Flat.layer β n H d (swapPath x c) (swapPath x (c+1)) := by
  let y := swapPath x
  change (∏ t, ((Kernel.transfer (β : ℝ) (Angular.canonical n) (· + (1, 0)) (· + (0, 1))
    (x t) (x (t+1)) : ℝ) : ℂ)) =
    ∏ c, ((Kernel.transfer (β : ℝ) (Angular.canonical n) (· + (1, 0)) (· + (0, 1))
      (y c) (y (c+1)) : ℝ) : ℂ)
  simp only [← Complex.ofReal_prod, Cycle.transfer_path]
  apply congrArg Complex.ofReal
  rw [Fintype.card_congr (swapPath (n := n) (H := H) (B := B) (d := d))]
  congr 1
  let f (t : ZMod H.val) (p : Section B d) :=
    Kernel.bond (β : ℝ) (Angular.canonical n (x t p)) (Angular.canonical n (x t (p + (1,0)))) *
    Kernel.bond (β : ℝ) (Angular.canonical n (x t p)) (Angular.canonical n (x t (p + (0,1)))) *
    Kernel.bond (β : ℝ) (Angular.canonical n (x t p)) (Angular.canonical n (x (t+1) p))
  let g (c : ZMod B.val) (p : Section H d) :=
    Kernel.bond (β : ℝ) (Angular.canonical n (y c p)) (Angular.canonical n (y c (p + (1,0)))) *
    Kernel.bond (β : ℝ) (Angular.canonical n (y c p)) (Angular.canonical n (y c (p + (0,1)))) *
    Kernel.bond (β : ℝ) (Angular.canonical n (y c p)) (Angular.canonical n (y (c+1) p))
  change (∏ t, ∏ p, f t p) = ∏ c, ∏ p, g c p
  rw [← Fintype.prod_prod_type (fun p : ZMod H.val × Section B d => f p.1 p.2),
    ← Fintype.prod_prod_type (fun p : ZMod B.val × Section H d => g p.1 p.2)]
  refine Fintype.prod_equiv swapSite _ _ fun ⟨t,c,z⟩ => ?_
  simp only [f, g, swapSite, Equiv.coe_fn_mk, y, swapPath_apply, Prod.mk_add_mk, add_zero]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate
end
