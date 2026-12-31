module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Drift.Exchange
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Drift.Exchange
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # The bond product in a moving transverse coordinate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Tilt (drift drift_apply shear shear_apply readTime)
open StatisticalMechanics Cylinder
open Light.Slab.Angular (Bits canonical)

variable (β : Length.Band) (n : ℕ)
section
variable (m b : ℕ+)

def siteWeight (x east north future : Bits n) : ℝ :=
  (Fintype.card (Bits n) : ℝ)⁻¹ *
  (Kernel.bond (β : ℝ) (canonical n x) (canonical n east) *
   Kernel.bond (β : ℝ) (canonical n x) (canonical n north) *
   Kernel.bond (β : ℝ) (canonical n x) (canonical n future))

/-- The last bond includes one horizontal translation at every time step,
including the join of the last and first layers. -/
theorem drifting_path (L : ℕ+) (x : ZMod L.val → Flat.Layer n m b) :
    (∏ t, drifting β n m b (x t) (x (t+1))) =
      ((∏ t, ∏ i : Flat.Section m b, siteWeight β n (x t i) (x t (i+(1,0)))
         (x t (i+(0,1))) (x (t+1) (i+(1,0))) : ℝ) : ℂ) := by
  let _ : DecidableEq (Flat.Section m b) := fun _ _ => Classical.propDecidable _
  let h := fun t => spanWeight β n m b (x t)
  let v := fun t => Kernel.vertical (β : ℝ) (canonical n) (x t) (drift n m b 1 (x (t+1)))
  let α := (Fintype.card (Bits n) : ℝ)⁻¹
  let c := (Fintype.card (Flat.Layer n m b) : ℝ)⁻¹
  have hc : c = ∏ _ : Flat.Section m b, α := by
    rw [Finset.prod_const,Finset.card_univ]
    dsimp only [c,Flat.Layer,α]
    rw [Fintype.card_fun,Nat.cast_pow,inv_pow]
  have he (t : ZMod L.val) : drifting β n m b (x t) (x (t+1)) =
      ((c * (h t * v t * h (t+1)) : ℝ) : ℂ) := by
    change ((c * (h t * v t * spanWeight β n m b (drift n m b 1 (x (t+1)))) : ℝ) : ℂ) = _
    rw [spanWeight_drift]
  have hshift : (∏ t : ZMod L.val, h (t+1)) = ∏ t, h t :=
    Equiv.prod_comp (Equiv.addRight (1:ZMod L.val)) h
  simp only [he,← Complex.ofReal_prod]
  apply congrArg Complex.ofReal
  calc
    _ = ∏ t, c * (h t * h t * v t) := by
      simp only [Finset.prod_mul_distrib,hshift]
      rw [mul_right_comm (∏ t, h t)]
    _ = _ := by
      refine Finset.prod_congr rfl fun t _ => ?_
      unfold h spanWeight
      rw [Cycle.half_mul_half,hc]
      simp only [v,Kernel.vertical,drift_apply,Int.cast_one,α,siteWeight,Finset.prod_mul_distrib]

end

variable (L m b : ℕ+)

private theorem local_product (x y : Layer n L b) :
    Skew.vertical (w n) (edge β n) x ^ 2 * Skew.across (edge β n) x y ^ 2 =
      ∏ j : Fin L.val, ∏ z : Fin b.val, siteWeight β n (x j z) (y j z)
        (x j (z+1)) (y (j-1) z) := by
  let J (a c : Bits n) := Kernel.bond (β : ℝ) (canonical n a) (canonical n c)
  have he (a c : Bits n) : edge β n a c ^ 2 = J a c :=
    (pow_two _).trans (Cycle.bond_half_mul (β : ℝ) _ _)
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
    (∏ i, half β n L b (x i) (x (i+1))) =
      ∏ i, ∏ j : Fin L.val, ∏ z : Fin b.val, siteWeight β n (x i j z) (x (i+1) j z)
        (x i j (z+1)) (x (i+1) (j-1) z) := by
  have hs := Equiv.prod_comp (Equiv.addRight (1:ZMod m.val))
    (fun i => Skew.vertical (w n) (edge β n) (x i))
  simp only [Equiv.coe_addRight] at hs
  simp_rw [← local_product]
  simp only [half,Skew.Q,Matrix.of_apply,Finset.prod_mul_distrib,hs,pow_two]

/-- The two-layer picture of the angled transfer is valid at every
pair of periods. No divisibility hypothesis is needed for the sheared
ordinary time coordinates. -/
theorem shear_path (x : ZMod L.val → Flat.Layer n m b) :
    (∏ i, halfMap β n L b (shear n L m b x i) (shear n L m b x (i+1))) =
      ∏ t, drifting β n m b (x t) (x (t+1)) := by
  let y := shear n L m b x
  let F (t : ZMod L.val) (p : Flat.Section m b) :=
    siteWeight β n (x t p) (x t (p+(1,0))) (x t (p+(0,1))) (x (t+1) (p+(1,0)))
  rw [drifting_path]
  change (∏ i, ((half β n L b (y i) (y (i+1)) : ℝ) : ℂ)) = ((∏ t, ∏ p, F t p : ℝ) : ℂ)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt
end
