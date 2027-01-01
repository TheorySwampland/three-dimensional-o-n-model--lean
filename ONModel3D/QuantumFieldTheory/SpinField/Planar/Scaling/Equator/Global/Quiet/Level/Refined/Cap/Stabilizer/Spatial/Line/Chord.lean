module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Triple.Radius
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Inverting a circle through the pole gives a straight line. In the half-space, the product of the three scale factors is exactly one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Line

open Set Metric Critical Critical.Interaction
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Disk (factor)
open Stress (reflection)
open Stress.Geometry (interaction_radius radius_sq reflection_apply reflection_symm reflection_orthogonal)
open scoped Matrix

variable {w p q n : ℂ} {r t b a : ℝ} {x : Point 2}

theorem fee {R T X Y Z P f g h : ℝ} (hR : 0 < R)
    (hf : f*X = R) (hg : g*Y = T) (hh : h*Z = R)
    (hy : Y = f^2*X - f*P + T) (hz : Z = g^2*Y + g*(f*P-2*T) + T) :
    h*g*f = 1 ∧ T*(h*(1-g)) = R-P := by
  have hy' : Y = f*R - f*P + T := by
    linear_combination hy + f*hf
  have hz' : Z = g*f*R := by
    linear_combination hz + (g-1)*hg + g*hy'
  have h₁ : h*g*f = 1 := by
    apply mul_right_cancel₀ hR.ne'
    linear_combination hh - h*hz'
  refine ⟨h₁,?_⟩
  linear_combination -h*hg + h*g*hy' + (R-P)*h₁

theorem through (hr : 0 < r) (ht : 0 < t) (hx : x ∈ future) (hL : ‖q-p‖^2 = t^2) :
    let y := Disk.turn p r x
    let z := Disk.turn q t y
    let v := planeLift q-planeLift p
    let k := factor p r z * (1-factor q t y)
    factor p r z * factor q t y * factor p r x = 1 ∧
      t^2*k = r^2 - 2*((x-planeLift p) ⬝ᵥ v) ∧ Disk.turn p r z = x + k • v := by
  intro y z v k
  let u := x-planeLift p
  let f := factor p r x
  let g := factor q t y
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
  have hl : radius v^2 = t^2 := by
    rw [show v = planeLift (q-p) from (Triple.lift_sub q p).symm,Disk.plane_radius,hL]
  have hy' := Triple.price q t (Disk.turn_future p hr hx)
  change g * radius (y-planeLift q)^2 = t^2 at hy'
  rw [hy] at hy'
  have hz' := Triple.price p r (Disk.turn_future q ht (Disk.turn_future p hr hx))
  change h * radius (z-planeLift p)^2 = r^2 at hz'
  rw [hz] at hz'
  have hv := Triple.first f u v
  have hu := Triple.second f g u v
  rw [hl] at hv hu
  obtain ⟨h₁,h₂⟩ := fee (sq_pos_of_pos hr) (Triple.price p r hx) hy' hz' hv hu
  refine ⟨h₁,h₂,?_⟩
  change h • (z-planeLift p) + planeLift p = x + (h*(1-g)) • v
  rw [hz]
  have he : h • (g • (f • u-v)+v) = (h*g*f) • u + (h*(1-g)) • v := by
    ext i
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring
  change h*g*f = 1 at h₁
  rw [he,h₁,one_smul]
  unfold u
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Line
end
