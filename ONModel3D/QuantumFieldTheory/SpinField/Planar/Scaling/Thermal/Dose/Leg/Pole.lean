module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Collinear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Axis

/-! Insert the real spin one half-step inside the ball on either
side of the axis. The difference belongs to the joint odd
space for the two half-turns reversing that axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical
open Critical.Interaction hiding radius
open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open Stress.Fusion.Odd
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {x : Point 2} {i j k : Fin 3}

def location (i : Fin 3) : Point 2 := Real.exp (-1/2) • axis i

theorem pole_radius (i : Fin 3) : radius (location i) = Real.exp (-1/2) := by
  rw [location,radius_smul (Real.exp_pos _).le]
  simp [axis,radius,Pi.single_apply]

theorem pole_ne (i : Fin 3) : location i ≠ 0 := by
  intro he
  have hh := pole_radius i
  rw [he] at hh
  exact (Real.exp_pos _).ne (by simpa [radius] using hh)

theorem pole_inside (i : Fin 3) : radius (location i) < 1 := by
  rw [pole_radius,Real.exp_lt_one_iff]
  norm_num

theorem reverse_axis (hij : i ≠ j) (hk : k = i ∨ k = j) :
    plane i j (-Real.pi) (location k) = -location k := by
  rw [location,← plane_mulVec,Matrix.mulVec_smul,plane_mulVec]
  rcases hk with rfl | rfl <;>
    simp [plane,axis,Pi.single_eq_of_ne hij,Pi.single_eq_of_ne hij.symm] <;> module

variable (h : Geometry K Δ)
include h

theorem Geometry.turn_pole (hx : x ≠ 0) (hx' : radius x < 1) (hij : i ≠ j) :
    turn (magneticExtension K) Δ i j t (pole K Δ x) = pole K Δ (plane i j t x) := by
  rw [pole_word hx hx',vector_eq_state,turn_state h.conformal hij _ _ (Layer.one x hx hx' 0).good]
  rfl

theorem Geometry.pole_pair (hij : i ≠ j) (hk : k = i ∨ k = j) (b : Bool) :
    turn (magneticExtension K) Δ i j (-Real.pi) (pole K Δ (signed b (location k))) =
      pole K Δ (signed (!b) (location k)) := by
  cases b
  · change turn _ _ _ _ _ (pole _ _ (-location k)) = pole _ _ (location k)
    rw [h.turn_pole (neg_ne_zero.mpr (pole_ne k)) (by rw [radius_neg]; exact pole_inside k) hij,
      ← plane_mulVec,Matrix.mulVec_neg,plane_mulVec,reverse_axis hij hk,neg_neg]
  · change turn _ _ _ _ _ (pole _ _ (location k)) = pole _ _ (-location k)
    rw [h.turn_pole (pole_ne k) (pole_inside k) hij,reverse_axis hij hk]

theorem Geometry.pole_axial (k : Fin 3) :
    pole K Δ (location k) - pole K Δ (-location k) ∈ axial K Δ k := by
  have ha := pole_real (K := K) (Δ := Δ) (pole_ne k) (pole_inside k)
  have hb := pole_real (K := K) (Δ := Δ) (neg_ne_zero.mpr (pole_ne k))
    (by rw [radius_neg]; exact pole_inside k)
  refine ⟨Submodule.sub_mem _ ha hb,fun i j hij hk => ?_⟩
  rw [map_sub,neg_sub]
  exact congrArg₂ (· - ·) (h.pole_pair hij.ne hk true) (h.pole_pair hij.ne hk false)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
