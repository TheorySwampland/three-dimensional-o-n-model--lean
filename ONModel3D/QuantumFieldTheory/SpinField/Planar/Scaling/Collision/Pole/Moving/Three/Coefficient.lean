module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Three
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Slab
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! The coefficient of the lower charge varies with the outer positive
label. The edge bound controls its product with the short-leg reading
without requiring that reading to have a limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter QFTInfra.Foundation
open Cloud (joint Close)
open Collision.Ring (factor factor_pos)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {b : ℕ → ℝ} {a y : Point 2}

private theorem joint_pair_continuous (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hne : a ≠ y) : ContinuousAt (fun x => joint ν z [x] [y]) a := by
  have hn : ([a] ++ [y]).Nodup := by simp [hne]
  refine (Cloud.resolved_of_nodup h hg hn).tendsto_joint h hg hn.disjoint
    (A := fun x => [x]) (B := fun _ => [y]) ?_ ?_
  · intro δ hδ
    filter_upwards [Metric.ball_mem_nhds a hδ] with x hx
    exact List.Forall₂.cons (Metric.mem_ball.mp hx) List.Forall₂.nil
  · exact fun _ hδ => Eventually.of_forall fun _ => Close.refl hδ _

private theorem joint_four_continuous (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) (ha : 0 < a 0) (hy : a 0 < y 0) :
    ContinuousAt (fun p : Point 2 × Point 2 => joint ν z [p.1,p.2] [y,y]) (0,a) := by
  have ha' : a ≠ 0 := fun e => ha.ne' (congrFun e 0)
  obtain ⟨w, hi⟩ := Cloud.isolated_right (x := y) (U := []) (V := [0,a])
    (by simp [ha.trans hy, hy])
  have hn : ([] ++ [0,a]).Nodup := by simp [ha'.symm]
  have hd : [y,y].Disjoint [0,a] := hi.replicate_disjoint hn.disjoint 2
  have hr : Cloud.Resolved ν z [0,a] [y,y] :=
    (Cloud.resolved_one h hg hu hc hi hn 2).comm h hg hd
  refine hr.tendsto_joint h hg hd.symm (A := fun p : Point 2 × Point 2 => [p.1,p.2])
    (B := fun _ => [y,y]) ?_ ?_
  · intro δ hδ
    filter_upwards [Metric.tendsto_nhds.mp (continuous_fst.tendsto ((0 : Point 2),a)) _ hδ,
      Metric.tendsto_nhds.mp (continuous_snd.tendsto ((0 : Point 2),a)) _ hδ] with p hp hq
    exact List.Forall₂.cons hp (List.Forall₂.cons hq List.Forall₂.nil)
  · exact fun _ hδ => Eventually.of_forall fun _ => Close.refl hδ _

theorem response_three_continuous (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) (ha : 0 < a 0) (hy : a 0 < y 0)
    {B : ℝ} (hB : 0 < B) :
    ContinuousAt (fun p : Point 2 × Point 2 => Odd.response ν z Δ B [p.1] [] [p.2] [y,y])
      (0,a) := by
  have hz : 0 ≠ y := fun e => (ha.trans hy).ne (congrFun e 0)
  have hne : a ≠ y := fun e => hy.ne (congrFun e 0)
  have h₁ : ContinuousAt (fun p : Point 2 × Point 2 => joint ν z [p.1] [y]) (0,a) :=
    (joint_pair_continuous h hg hz).tendsto.comp (continuous_fst.tendsto ((0 : Point 2),a))
  have h₂ : ContinuousAt (fun p : Point 2 × Point 2 => joint ν z [p.2] [y]) (0,a) :=
    (joint_pair_continuous h hg hne).tendsto.comp (continuous_snd.tendsto ((0 : Point 2),a))
  have he : ∀ᶠ p : Point 2 × Point 2 in 𝓝 (0,a), p.2 ≠ y :=
    (continuous_snd.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hne
  have hf := factor_pos Δ hB
  refine ((((h₁.const_mul 2).mul h₂).add (joint_four_continuous h hg hu hc ha hy)).div_const
    (8 * factor Δ B ^ 2)).congr ?_
  filter_upwards [he] with p hp
  rw [div_eq_iff (by positivity : 8 * factor Δ B ^ 2 ≠ 0), mul_comm (Odd.response ..),
    response_three h.toRegular hg hp hB]
  rfl

private theorem abs_leg_le (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hy : y ≠ 0) {v : Point 2} (hv : v ≠ 0) :
    |leg ν z Δ y v| ≤ 2 * powerKernel Δ 0 y := by
  have hd : ([0,0] : List (Point 2)).Disjoint [v,y] := by simp [List.Disjoint, hv.symm, hy.symm]
  have he := Cloud.joint_edge_power h hg hu hd
  have hp : 0 < powerKernel Δ 0 v := factor_pos Δ (radius_pos (sub_ne_zero.mpr hv.symm))
  rw [leg, abs_div, abs_of_nonneg (Cloud.joint_nonneg h.toRegular hg hd),
    abs_of_pos hp, div_le_iff₀ hp]
  simp [Cloud.joint_pair h hg hu hy.symm] at he
  linarith only [(abs_le.mp he).2]

theorem moving_lower_charge (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) (hne : a ≠ y) (hy : y ≠ 0) :
    Tendsto (fun p : Point 2 × Point 2 =>
      2 * leg ν z Δ y p.1 * joint ν z [p.2] [y] -
        2 * powerKernel Δ 0 y * joint ν z [a] [y] * leg ν z Δ tip p.1)
      ((𝓝[≠] 0) ×ˢ 𝓝 a) (𝓝 0) := by
  let L := (𝓝[≠] (0 : Point 2)) ×ˢ 𝓝 a
  have h₁ : Tendsto Prod.fst L (𝓝[≠] (0 : Point 2)) := tendsto_fst
  have h₂ : Tendsto Prod.snd L (𝓝 a) := tendsto_snd
  have ht := ((joint_pair_continuous h hg hne).tendsto.comp h₂).sub_const (joint ν z [a] [y])
  rw [sub_self] at ht
  have hb := ht.zero_mul_isBoundedUnder_le (g := fun p => leg ν z Δ y p.1)
    (isBoundedUnder_of_eventually_le (a := 2 * powerKernel Δ 0 y) (by
      filter_upwards [h₁.eventually self_mem_nhdsWithin] with p hp
      rw [Function.comp_apply, Real.norm_eq_abs]
      exact abs_leg_le h hg hu hy hp))
  have hl := ((one h hg hu hc hy).comp h₁).const_mul (2 * joint ν z [a] [y])
  have he := (hb.const_mul 2).add hl
  rw [mul_zero, mul_zero, add_zero] at he
  refine he.congr fun p => ?_
  simp only [Function.comp_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
