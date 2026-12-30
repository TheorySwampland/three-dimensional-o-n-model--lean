module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Mark.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring

/-! The same thermal torus weight is obtained from ordinary flat
bonds or from diagonal half-steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Tilt (around aroundSite around_site_east around_site_north around_site_time)
open StatisticalMechanics.Cylinder
open High (Torus)
open scoped InnerProductSpace

variable (β : Length.Band)

private theorem edge_sq (n : ℕ) (a c : Angular.Bits n) :
    edge β n a c ^ 2 = Kernel.bond (β : ℝ) (Angular.canonical n a) (Angular.canonical n c) := by
  rw [edge, Skew.edge, pow_two, ← Real.exp_add, Kernel.bond]
  congr 1
  ring

/-- The tilted half-step factors give the exact same periodic path weight
as the ordinary flat transfer factors. -/
theorem around_path (n : ℕ) (L m b : ℕ+) (hm : m.val ∣ L.val)
    (u : Torus L m b → Angular.Bits n) :
    ((∏ i : ZMod m.val, half β n L b (around n L m b hm u i) (around n L m b hm u (i+1)) : ℝ) : ℂ) =
      ∏ t : ZMod L.val, Strip.Flat.layer β n m b (Cycle.row u t) (Cycle.row u (t+1)) := by
  let v := around n L m b hm u
  let site := aroundSite L m b hm
  let x (i : ZMod m.val) (j : Fin L.val) (z : Fin b.val) := site (i,j,z)
  let α : ℝ := (Fintype.card (Angular.Bits n) : ℝ)⁻¹
  let J (p q : Torus L m b) :=
    Kernel.bond (β : ℝ) (Angular.canonical n (u p)) (Angular.canonical n (u q))
  let east (p : Torus L m b) : Torus L m b := (p.1,p.2.1+1,p.2.2)
  let north (p : Torus L m b) : Torus L m b := (p.1,p.2.1,p.2.2+1)
  let time (p : Torus L m b) : Torus L m b := (p.1+1,p.2)
  have hx (i : ZMod m.val) (j : Fin L.val) (z : Fin b.val) :
      x (i+1) j z = east (x i j z) :=
    around_site_east L m b hm i j z
  have hy (i : ZMod m.val) (j : Fin L.val) (z : Fin b.val) :
      x i j (z+1) = north (x i j z) :=
    around_site_north L m b hm i j z
  have ht (i : ZMod m.val) (j : Fin L.val) (z : Fin b.val) :
      x (i+1) (j-1) z = time (x i j z) :=
    around_site_time L m b hm i j z
  let f (i : ZMod m.val) := Skew.vertical (w n) (edge β n) (v i)
  let g (i : ZMod m.val) := Skew.across (edge β n) (v i) (v (i+1))
  have hvertical (i : ZMod m.val) :
      f i ^ 2 = ∏ j : Fin L.val, ∏ z : Fin b.val, α * J (x i j z) (north (x i j z)) := by
    simp only [f, Skew.vertical, ← Finset.prod_pow, mul_pow, w_sq, edge_sq]
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun z _ => ?_
    change α * J (x i j z) (x i j (z+1)) = _
    rw [hy]
  have hcross (i : ZMod m.val) :
      g i ^ 2 = ∏ j : Fin L.val, ∏ z : Fin b.val,
        J (x i j z) (east (x i j z)) * J (x i j z) (time (x i j z)) := by
    have hshift :
        (∏ j : Fin L.val, ∏ z : Fin b.val, J (x i (j+1) z) (x (i+1) j z)) =
          ∏ j : Fin L.val, ∏ z : Fin b.val, J (x i j z) (x (i+1) (j-1) z) := by
      simpa only [add_sub_cancel_right] using
        (Skew.prod_shift (fun j : Fin L.val => ∏ z, J (x i j z) (x (i+1) (j-1) z)))
    simp only [g, Skew.across, Skew.link, ← Finset.prod_pow, mul_pow, edge_sq,
      Finset.prod_mul_distrib]
    change (∏ j : Fin L.val, ∏ z : Fin b.val, J (x i j z) (x (i+1) j z)) *
      (∏ j : Fin L.val, ∏ z : Fin b.val, J (x i (j+1) z) (x (i+1) j z)) = _
    rw [hshift]
    simp only [ht]
    simp only [hx]
  let G (p : Torus L m b) := α * (J p (east p) * J p (north p) * J p (time p))
  have hweight : (∏ i, half β n L b (v i) (v (i+1))) = ∏ p : Torus L m b, G p := by
    have hshift : (∏ i : ZMod m.val, f (i+1)) = ∏ i, f i :=
      Equiv.prod_comp (Equiv.addRight (1 : ZMod m.val)) f
    calc
      _ = (∏ i, f i) * (∏ i, f (i+1)) * ∏ i, g i ^ 2 := by
        simp only [half, Skew.Q, Matrix.of_apply, Finset.prod_mul_distrib, f, g]
      _ = (∏ i, f i ^ 2) * ∏ i, g i ^ 2 := by
        rw [hshift, Finset.prod_pow Finset.univ 2 f, pow_two (∏ i, f i)]
      _ = ∏ i : ZMod m.val, ∏ j : Fin L.val, ∏ z : Fin b.val, G (x i j z) := by
        simp only [hvertical, hcross, G, Finset.prod_mul_distrib]
        ring
      _ = _ := by
        rw [← Equiv.prod_comp site G]
        simp only [Fintype.prod_prod_type, x]
  change ((∏ i, half β n L b (v i) (v (i+1)) : ℝ) : ℂ) = _
  rw [hweight]
  change ((∏ p : Torus L m b, G p : ℝ) : ℂ) =
    ∏ t : ZMod L.val,
      ((Kernel.transfer (β : ℝ) (Angular.canonical n) (fun i : Flat.Section m b => i+(1,0))
        (·+(0,1)) (Cycle.row u t) (Cycle.row u (t+1)) : ℝ) : ℂ)
  rw [← Complex.ofReal_prod]
  apply congrArg Complex.ofReal
  let e := Equiv.curry (ZMod L.val) (Flat.Section m b) (Angular.Bits n)
  rw [Cycle.transfer_path, ← Fintype.card_congr e, Fintype.card_fun, Nat.cast_pow, ← inv_pow]
  change (∏ p : Torus L m b, α * (J p (east p) * J p (north p) * J p (time p))) = _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun q _ => ?_
  obtain ⟨y, z⟩ := q
  simp [J, east, north, time, Cycle.row, Prod.mk_add_mk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt
end
