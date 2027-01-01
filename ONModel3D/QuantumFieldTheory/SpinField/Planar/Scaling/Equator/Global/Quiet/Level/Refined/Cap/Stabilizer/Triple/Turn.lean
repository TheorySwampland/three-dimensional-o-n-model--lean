module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Triple.Radius
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conjugate the middle circle in the upper half-space, retaining the point map and its conformal factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Triple

open Set Metric Critical Critical.Interaction
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Disk (factor turn)
open Stress.Geometry (interaction_radius radius_sq)

variable {p q w z : ℂ} {r b a : ℝ} {x : Point 2}

theorem combine {u v : Point 2} {f g h a : ℝ}
    (hv : h*(1-g) = a*(1-h*g*f)) :
    h • (g • (f • u - v) + v) =
      (h*g*f) • (u - a • v) + a • v := by
  ext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  linear_combination v i * hv

theorem conjugate (hr : 0 < r) (hb : 0 < b) (hx : x ∈ future)
    (hL : b^2 < ‖q-p‖^2) (ha : a*(‖q-p‖^2-b^2) = r^2) :
    let c := p+a • (q-p)
    let y := Disk.turn p r x
    let z := Disk.turn q b y
    factor p r z * factor q b y * factor p r x = factor c (a*b) x ∧
      Disk.turn p r z = Disk.turn c (a*b) x := by
  intro c y z
  let u := x-planeLift p
  let v := planeLift q-planeLift p
  let f := factor p r x
  let g := factor q b y
  let h := factor p r z
  have hy : y-planeLift q = f • u-v := by
    change f • u + planeLift p - planeLift q = _
    unfold v
    abel
  have hz : z-planeLift p = g • (f • u-v) + v := by
    change g • (y-planeLift q) + planeLift q - planeLift p = _
    rw [hy]
    unfold v
    abel
  have hl : radius v^2 = ‖q-p‖^2 := by
    rw [show v = planeLift (q-p) from (lift_sub q p).symm,Disk.plane_radius]
  rw [← hl] at hL ha
  have hy' := price q b (Disk.turn_future p hr hx)
  change g * radius (y-planeLift q)^2 = b^2 at hy'
  rw [hy] at hy'
  have hz' := price p r (Disk.turn_future q hb (Disk.turn_future p hr hx))
  change h * radius (z-planeLift p)^2 = r^2 at hz'
  rw [hz] at hz'
  obtain ⟨h₁,h₂⟩ := fee hL ha (price p r hx) hy' hz' (first f u v) (second f g u v)
  have hc : planeLift c = planeLift p + a • v := lift_affine p q a
  have he : h*g*f = factor c (a*b) x := by
    change h*g*f = (a*b)^2 / radius (x-planeLift c)^2
    rw [eq_div_iff (sq_pos_of_pos (Disk.centre_pos c hx)).ne',
      hc,← sub_sub,mul_pow]
    rw [← final a u v] at h₂
    exact h₂
  refine ⟨he,?_⟩
  change h • (z-planeLift p) + planeLift p =
    factor c (a*b) x • (x-planeLift c) + planeLift c
  rw [hz,← he,hc,← sub_sub]
  change h • (g • (f • u-v)+v) + planeLift p =
    (h*g*f) • (u-a • v) + (planeLift p + a • v)
  rw [combine h₁]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Triple
end
