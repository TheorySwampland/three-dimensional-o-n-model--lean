module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Pair

/-! The two-label radial Gram entry in the four-point crossing frame.
All four component labels are free, including the antisymmetric pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel

open Critical
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Filter MeasureTheory Stress Stress.Geometry
open Stress.Insertion Stress.Insertion.Radial
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit position position_radius
  antipodal vacuum order doublet shot)
open Crossing.Mobius (frame point point_injective Interior)
open Trigonometric (Equivariant)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t s e : ℝ} {x : Point 2} {z : ℂ} {P : FieldLaw 2}
    {S : LatticeFamily}

open Dose.Neutral.Dipole (raw_inner directed interior)

variable (h : Dose.Leg.Geometry K Δ) (ht : 0 < t) (ht' : t < 1)
    (hz : ‖z‖ = 1) (i j u v : Fin 2)

include h ht ht' hz

theorem gram :
    ⟪leg K Δ t unitAxis i j,leg K Δ t (point z) u v⟫_ℝ =
      (4*t^2)^(2*Δ) * K 4 ![v,u,i,j] (point ∘ frame (((t^2:ℝ):ℂ)*z)) := by
  have h₁ := antipodal axis_unit ht ht'
  have h₂ := antipodal (point_unit hz) ht ht'
  let a := h₁.word ![i,j]
  let b := h₂.word ![u,v]
  let L : Fin 4 → Fin 2 := Fin.append a.label b.label
  let X : Config 2 4 := Fin.append a.outer b.point
  have hi : Function.Injective X := a.joint_distinct b
  have hh := (kernel_conformal h 4 L X hi).1 1 0 t (by simp) ht
  simp only [Matrix.one_mulVec,add_zero,Nat.cast_ofNat,neg_mul,Real.rpow_neg ht.le] at hh
  have hw : a.scale Δ = t^(4*Δ) := Dose.Neutral.Dipole.weight ht ht' i
  have hl : L = ![v,u,i,j] ∘ order := by funext k; fin_cases k <;> rfl
  have hx : t • X = (point ∘ frame (((t^2:ℝ):ℂ)*z)) ∘ order := directed hz ht ht' i u
  have hp : (2*t)^(2*Δ) * (2*t)^(2*Δ) = (4*t^2)^(2*Δ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),show 2*t*(2*t) = 4*t^2 by ring]
  rw [leg,leg,real_inner_smul_left,real_inner_smul_right,← mul_assoc,hp,
    state,dite_eq_left h₁,state,dite_eq_left h₂,raw_inner h]
  change _ * ((a.scale Δ)⁻¹ * K 4 L X) = _
  rw [hw,← hh]
  change _ * K 4 L (t • X) = _
  rw [hl,hx]
  exact congrArg ((4*t^2)^(2*Δ) * ·)
    (kernel_reindex h ![v,u,i,j] (point_injective.comp (interior hz ht ht').frame_injective))

theorem heat (hs : UnitRadius s) :
    ⟪leg K Δ t unitAxis i j,flow (magneticExtension K) Δ s (leg K Δ t (point z) u v)⟫_ℝ =
      (4*(t^2*s))^(2*Δ) * K 4 ![v,u,i,j] (point ∘ frame (((t^2*s:ℝ):ℂ)*z)) := by
  have hr := hs.sqrt
  have hrt : Real.sqrt s*t < 1 :=
    (mul_le_of_le_one_left ht.le hr.2).trans_lt ht'
  have ht₁ : (Real.sqrt s*t)^2 = t^2*s := by rw [mul_pow,Real.sq_sqrt hs.1.le,mul_comm]
  have hh := flow_inner h.conformal h.bounded hr hr (leg K Δ t unitAxis i j)
    (leg K Δ t (point z) u v)
  rw [Real.mul_self_sqrt hs.1.le,leg_flow h ht ht' hr axis_unit,
    leg_flow h ht ht' hr (point_unit hz),gram h (mul_pos hr.1 ht) hrt hz,ht₁] at hh
  exact hh.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel
end
