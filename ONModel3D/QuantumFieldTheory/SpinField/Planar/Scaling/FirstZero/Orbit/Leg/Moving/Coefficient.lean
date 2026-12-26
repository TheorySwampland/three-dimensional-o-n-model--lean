module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Three
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Plane

/-! Boundedness of the short leg permits replacing the moving
lower-charge coefficient by its value at the limiting point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Filter Collision QFTInfra.Foundation
open Return (Tail)
open Pole (Admits tip unit_tip)
open Collision.Ring (factor factor_pos)
open scoped Topology
open Cloud (Close)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {U : Tail} {a y : Point 2}

private theorem joint_pair_continuous (h : Sample ν S z μ Δ U)
    (hne : a ≠ y) : ContinuousAt (fun x => joint U ν z [x] [y]) a := by
  have hn : ([a] ++ [y]).Nodup := by simp [hne]
  refine (resolved_of_nodup h hn).tendsto_joint h hn.disjoint
    (A := fun x => [x]) (B := fun _ => [y]) ?_ ?_
  · intro δ hδ
    filter_upwards [Metric.ball_mem_nhds a hδ] with x hx
    exact List.Forall₂.cons (Metric.mem_ball.mp hx) List.Forall₂.nil
  · exact fun _ hδ => Eventually.of_forall fun _ => Close.refl hδ _

private theorem joint_four_continuous (h : Sample ν S z μ Δ U)
    (ha : 0 < a 0) (hy : a 0 < y 0) :
    ContinuousAt (fun p : Point 2 × Point 2 => joint U ν z [p.1,p.2] [y,y]) (0,a) := by
  have ha' : a ≠ 0 := fun e => ha.ne' (congrFun e 0)
  obtain ⟨w, hi⟩ := Cloud.isolated_right (x := y) (U := []) (V := [0,a])
    (by simp [ha.trans hy, hy])
  have hn : ([] ++ [0,a]).Nodup := by simp [ha'.symm]
  have hd : [y,y].Disjoint [0,a] := hi.replicate_disjoint hn.disjoint 2
  have hr : Resolved U ν z [0,a] [y,y] :=
    (resolved_one h hi hn 2).comm h hd
  refine hr.tendsto_joint h hd.symm (A := fun p : Point 2 × Point 2 => [p.1,p.2])
    (B := fun _ => [y,y]) ?_ ?_
  · intro δ hδ
    filter_upwards [Metric.tendsto_nhds.mp (continuous_fst.tendsto ((0 : Point 2),a)) _ hδ,
      Metric.tendsto_nhds.mp (continuous_snd.tendsto ((0 : Point 2),a)) _ hδ] with p hp hq
    exact List.Forall₂.cons hp (List.Forall₂.cons hq List.Forall₂.nil)
  · exact fun _ hδ => Eventually.of_forall fun _ => Close.refl hδ _

theorem response_three_continuous (h : Sample ν S z μ Δ U)
    (ha : 0 < a 0) (hy : a 0 < y 0)
    {B : ℝ} (hB : 0 < B) :
    ContinuousAt (fun p : Point 2 × Point 2 => response U ν z Δ B [p.1] [] [p.2] [y,y])
      (0,a) := by
  have hz : 0 ≠ y := fun e => (ha.trans hy).ne (congrFun e 0)
  have hne : a ≠ y := fun e => hy.ne (congrFun e 0)
  have h₁ : ContinuousAt (fun p : Point 2 × Point 2 => joint U ν z [p.1] [y]) (0,a) :=
    (joint_pair_continuous h hz).tendsto.comp (continuous_fst.tendsto ((0 : Point 2),a))
  have h₂ : ContinuousAt (fun p : Point 2 × Point 2 => joint U ν z [p.2] [y]) (0,a) :=
    (joint_pair_continuous h hne).tendsto.comp (continuous_snd.tendsto ((0 : Point 2),a))
  have he : ∀ᶠ p : Point 2 × Point 2 in 𝓝 (0,a), p.2 ≠ y :=
    (continuous_snd.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hne
  have hf := factor_pos Δ hB
  refine ((((h₁.const_mul 2).mul h₂).add (joint_four_continuous h ha hy)).div_const
    (8 * factor Δ B ^ 2)).congr ?_
  filter_upwards [he] with p hp
  rw [div_eq_iff (by positivity : 8 * factor Δ B ^ 2 ≠ 0), mul_comm (response ..),
    response_three U h.toRegular h.grid hp hB]
  rfl

theorem moving_lower_charge (h : Sample ν S z μ Δ U)
    (hne : a ≠ y) (hy : y ≠ 0) :
    Tendsto (fun p : Point 2 × Point 2 =>
      2 * leg U ν z Δ y p.1 * joint U ν z [p.2] [y] -
        2 * powerKernel Δ 0 y * joint U ν z [a] [y] * leg U ν z Δ tip p.1)
      ((𝓝[≠] 0) ×ˢ 𝓝 a) (𝓝 0) := by
  let L := (𝓝[≠] (0 : Point 2)) ×ˢ 𝓝 a
  have h₁ : Tendsto Prod.fst L (𝓝[≠] (0 : Point 2)) := tendsto_fst
  have h₂ : Tendsto Prod.snd L (𝓝 a) := tendsto_snd
  have ht := ((joint_pair_continuous h hne).tendsto.comp h₂).sub_const (joint U ν z [a] [y])
  rw [sub_self] at ht
  have hb := ht.zero_mul_isBoundedUnder_le (g := fun p => leg U ν z Δ y p.1)
    (isBoundedUnder_of_eventually_le (a := 2 * powerKernel Δ 0 y) (by
      filter_upwards [h₁.eventually self_mem_nhdsWithin] with p hp
      rw [Function.comp_apply, Real.norm_eq_abs]
      exact abs_leg_le h hy hp))
  have hl := ((one h hy).comp h₁).const_mul (2 * joint U ν z [a] [y])
  have he := (hb.const_mul 2).add hl
  rw [mul_zero, mul_zero, add_zero] at he
  refine he.congr fun p => ?_
  simp only [Function.comp_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
