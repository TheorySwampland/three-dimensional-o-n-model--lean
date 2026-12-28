module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Moving.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Moving.Three

/-! The lower charge and the full three-leg comparison persist under motion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Filter Collision QFTInfra.Foundation
open FirstZero.Return (Tail)
open Pole (tip near_three_admits near_three_wall)
open Collision.Ring (Gauge)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Gauge} {U : Tail}

theorem moving_lower_charge_at {a y : Point 2} (h : SampleAt ν S z μ Γ U) {K : ℝ} (hK : 0 < K)
    (hne : a ≠ y) (hy : y ≠ 0) :
    Tendsto (fun p : Point 2 × Point 2 =>
      2 * legAt U ν z Γ y p.1 * joint U ν z [p.2] [y] -
        2 * Γ.kernel 0 y * joint U ν z [a] [y] * legAt U ν z Γ tip p.1)
      (approach Γ K ×ˢ 𝓝 a) (𝓝 0) := by
  let L := approach Γ K ×ˢ 𝓝 a
  have h₁ : Tendsto Prod.fst L (approach Γ K) := tendsto_fst
  have h₂ : Tendsto Prod.snd L (𝓝 a) := tendsto_snd
  have ht := ((joint_pair_continuous_at h hne).tendsto.comp h₂).sub_const (joint U ν z [a] [y])
  rw [sub_self] at ht
  have hb := ht.zero_mul_isBoundedUnder_le (g := fun p => legAt U ν z Γ y p.1)
    (isBoundedUnder_of_eventually_le (a := 2 * Γ.kernel 0 y) (by
      filter_upwards [(h₁.mono_right (approach_le Γ K)).eventually self_mem_nhdsWithin] with p hp
      rw [Function.comp_apply, Real.norm_eq_abs]
      exact abs_leg_le_at h hy hp))
  have hl := ((one_at h hK hy).comp h₁).const_mul (2 * joint U ν z [a] [y])
  have he := (hb.const_mul 2).add hl
  rw [mul_zero, mul_zero, add_zero] at he
  refine he.congr fun p => ?_
  simp only [Function.comp_apply]
  ring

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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg
