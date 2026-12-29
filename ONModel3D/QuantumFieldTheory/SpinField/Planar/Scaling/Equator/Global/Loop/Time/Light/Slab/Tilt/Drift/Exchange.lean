module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Drift.Weight
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Exchanging a closed angled path with a sheared ordinary path -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt

open StatisticalMechanics Cylinder Filter
open scoped ComplexOrder Topology Matrix.Norms.L2Operator Matrix


open NonGaussian (betaChi)
open Angular (Bits canonical)

variable (n : ℕ) (L m b : ℕ+)

/-- Read the same spin at longitudinal coordinate minus the time. The
second coordinate of the ordinary layer already includes the shear. -/
def shear : (ZMod L.val → Flat.Layer n m b) ≃ (ZMod m.val → Layer n L b) where
  toFun x i j z := x (-(ZMod.finEquiv L.val j)) (i,ZMod.finEquiv b.val z)
  invFun y t p := y p.1 ((ZMod.finEquiv L.val).symm (-t)) ((ZMod.finEquiv b.val).symm p.2)
  left_inv x := by funext t p; simp
  right_inv y := by funext i j z; simp

theorem shear_apply (x : ZMod L.val → Flat.Layer n m b) (i : ZMod m.val)
    (j : Fin L.val) (z : Fin b.val) :
    shear n L m b x i j z = x (-(ZMod.finEquiv L.val j)) (i,ZMod.finEquiv b.val z) := rfl

private theorem local_product (x y : Layer n L b) :
    Skew.vertical (w n) (edge n) x ^ 2 * Skew.across (edge n) x y ^ 2 =
      ∏ j : Fin L.val, ∏ z : Fin b.val, siteWeight n (x j z) (y j z)
        (x j (z+1)) (y (j-1) z) := by
  let J (a c : Bits n) := Kernel.bond betaChi (canonical n a) (canonical n c)
  have he (a c : Bits n) : edge n a c ^ 2 = J a c :=
    (pow_two _).trans (Cycle.bond_half_mul betaChi _ _)
  have hs : (∏ j : Fin L.val, ∏ z : Fin b.val, J (x (j+1) z) (y j z)) =
      ∏ j : Fin L.val, ∏ z : Fin b.val, J (x j z) (y (j-1) z) := by
    simpa only [add_sub_cancel_right] using Skew.prod_shift
      (fun j : Fin L.val => ∏ z : Fin b.val, J (x j z) (y (j-1) z))
  simp only [Skew.vertical,Skew.across,Skew.link,← Finset.prod_pow,
    mul_pow,w_sq,he,siteWeight,Finset.prod_mul_distrib]
  rw [hs]
  dsimp only [J]
  ring

private theorem weighted (x : ZMod m.val → Layer n L b) :
    (∏ i, half n L b (x i) (x (i+1))) =
      ∏ i, ∏ j : Fin L.val, ∏ z : Fin b.val, siteWeight n (x i j z) (x (i+1) j z)
        (x i j (z+1)) (x (i+1) (j-1) z) := by
  have hs := Equiv.prod_comp (Equiv.addRight (1:ZMod m.val))
    (fun i => Skew.vertical (w n) (edge n) (x i))
  simp only [Equiv.coe_addRight] at hs
  simp_rw [← local_product]
  simp only [half,Skew.Q,Matrix.of_apply,Finset.prod_mul_distrib,hs,pow_two]

private def readTime (L : ℕ+) : Fin L.val ≃ ZMod L.val :=
  (ZMod.finEquiv L.val).toEquiv.trans (Equiv.neg _)

/-- The two-layer picture of the angled transfer is valid at every
pair of periods. No divisibility hypothesis is needed for the sheared
ordinary time coordinates. -/
theorem shear_path (x : ZMod L.val → Flat.Layer n m b) :
    (∏ i, halfMap n L b (shear n L m b x i) (shear n L m b x (i+1))) =
      ∏ t, drifting n m b (x t) (x (t+1)) := by
  let y := shear n L m b x
  let F (t : ZMod L.val) (p : Flat.Section m b) :=
    siteWeight n (x t p) (x t (p+(1,0))) (x t (p+(0,1))) (x (t+1) (p+(1,0)))
  rw [drifting_path]
  change (∏ i, ((half n L b (y i) (y (i+1)) : ℝ) : ℂ)) = ((∏ t, ∏ p, F t p : ℝ) : ℂ)
  rw [← Complex.ofReal_prod]
  apply congrArg Complex.ofReal
  rw [weighted,Finset.prod_comm]
  refine Eq.trans ?_ (Equiv.prod_comp (readTime L) (fun t => ∏ p, F t p))
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (Equiv.prod_comp (ZMod.finEquiv b.val).toEquiv
    (fun z => F (readTime L j) (i,z)))
  refine Finset.prod_congr rfl fun z _ => ?_
  have ht : -(ZMod.finEquiv L.val (j-1)) = readTime L j + 1 := by
    change _ = -ZMod.finEquiv L.val j + 1
    rw [map_sub,map_one]
    abel
  simp only [F,y,shear_apply,ht,map_add,map_one,Prod.mk_add_mk,add_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt
end
