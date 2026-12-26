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
open Collision.Ring (Gauge)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {Γ : Gauge} {U : Tail}

theorem moving_three_at (h : SampleAt ν S z μ Γ U) {K : ℝ} (hK : 0 < K) {a y : Point 2}
    (ha : 0 < a 0) (hy : a 0 < y 0) :
    Tendsto (fun p : Point 2 × Point 2 => joint U ν z [0,0,p.2] [p.1,y,y] / Γ.kernel 0 p.1 -
      joint U ν z [0,a] [y,y] * legAt U ν z Γ tip p.1) (approach Γ K ×ˢ 𝓝 a) (𝓝 0) := by
  have ha' : a ≠ 0 := fun e => ha.ne' (congrFun e 0)
  have hy' : y ≠ 0 := fun e => (ha.trans hy).ne' (congrFun e 0)
  have hne : a ≠ y := fun e => hy.ne (congrFun e 0)
  obtain ⟨B, hb, hB, had⟩ := near_three_admits ha' hy' hne
  have hf := moving_at h hK (a := a) (X := fun x => [x]) (Y := fun _ => [y,y])
    hb (d := 5) (by decide) hB had (near_three_wall ha hy)
    (response_three_continuous_at h ha hy hb)
  have ht := (hf.const_mul (8 * Γ.rate B ^ 2)).sub (moving_lower_charge_at h hK hne hy')
  rw [mul_zero, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_snd.eventually (eventually_ne_nhds hne)] with p hp
  rw [packetAt, mul_sub, ← mul_div_assoc, ← mul_assoc (8 * Γ.rate B ^ 2),
    response_three_at U h.toSeparatedBound Γ hp hb, response_three_at U h.toSeparatedBound Γ hne hb]
  simp only [List.cons_append, List.nil_append, h.joint_pair hy'.symm, legAt]
  ring

theorem moving_three (h : Sample ν S z μ Δ U) {a y : Point 2}
    (ha : 0 < a 0) (hy : a 0 < y 0) :
    Tendsto (fun p : Point 2 × Point 2 => joint U ν z [0,0,p.2] [p.1,y,y] / powerKernel Δ 0 p.1 -
      joint U ν z [0,a] [y,y] * leg U ν z Δ tip p.1) ((𝓝[≠] 0) ×ˢ 𝓝 a) (𝓝 0) := by
  have ht := moving_three_at h.general (by norm_num : (0 : ℝ) < 16) ha hy
  rw [approach_power h.toRegular] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
