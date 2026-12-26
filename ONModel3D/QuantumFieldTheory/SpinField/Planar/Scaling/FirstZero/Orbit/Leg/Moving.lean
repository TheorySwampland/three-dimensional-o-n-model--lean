module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Moving.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Moving.One
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Moving.Three

/-! The moving positive exterior point remains in the open slab.
Subtracting its lower-charge contribution leaves the three-leg limit
on the chosen tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Filter Collision QFTInfra.Foundation
open Return (Tail)
open Pole (tip near_three_admits near_three_wall)
open Collision.Ring (factor)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {U : Tail}

theorem moving_three (h : Sample ν S z μ Δ U) {a y : Point 2}
    (ha : 0 < a 0) (hy : a 0 < y 0) :
    Tendsto (fun p : Point 2 × Point 2 => joint U ν z [0,0,p.2] [p.1,y,y] / powerKernel Δ 0 p.1 -
      joint U ν z [0,a] [y,y] * leg U ν z Δ tip p.1) ((𝓝[≠] 0) ×ˢ 𝓝 a) (𝓝 0) := by
  have ha' : a ≠ 0 := fun e => ha.ne' (congrFun e 0)
  have hy' : y ≠ 0 := fun e => (ha.trans hy).ne' (congrFun e 0)
  have hne : a ≠ y := fun e => hy.ne (congrFun e 0)
  obtain ⟨B, hb, hB, had⟩ := near_three_admits ha' hy' hne
  have hf := moving h (a := a) (X := fun x => [x]) (Y := fun _ => [y,y])
    hb (d := 5) (by decide) hB had (near_three_wall ha hy)
    (response_three_continuous h ha hy hb)
  have ht := (hf.const_mul (8 * factor Δ B ^ 2)).sub (moving_lower_charge h hne hy')
  rw [mul_zero, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_snd.eventually (eventually_ne_nhds hne)] with p hp
  rw [packet, mul_sub, ← mul_div_assoc, ← mul_assoc (8 * factor Δ B ^ 2),
    response_three U h.toRegular h.grid hp hb, response_three U h.toRegular h.grid hne hb]
  simp only [List.cons_append, List.nil_append, joint_pair h hy'.symm, leg]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
