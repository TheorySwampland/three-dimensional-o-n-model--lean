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
open Pole (tip)
open Collision.Ring (Gauge)
open scoped Topology
open Cloud (Close)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {Γ : Gauge} {U : Tail} {a y : Point 2}

private theorem joint_pair_continuous (h : SampleAt ν S z μ Γ U)
    (hne : a ≠ y) : ContinuousAt (fun x => joint U ν z [x] [y]) a := by
  have hn : ([a] ++ [y]).Nodup := by simp [hne]
  refine (resolved_of_nodup_at h hn).tendsto_joint_at h hn.disjoint
    (A := fun x => [x]) (B := fun _ => [y]) ?_ ?_
  · intro δ hδ
    filter_upwards [Metric.ball_mem_nhds a hδ] with x hx
    exact List.Forall₂.cons (Metric.mem_ball.mp hx) List.Forall₂.nil
  · exact fun _ hδ => Eventually.of_forall fun _ => Close.refl hδ _

private theorem joint_four_continuous (h : SampleAt ν S z μ Γ U)
    (ha : 0 < a 0) (hy : a 0 < y 0) :
    ContinuousAt (fun p : Point 2 × Point 2 => joint U ν z [p.1,p.2] [y,y]) (0,a) := by
  have ha' : a ≠ 0 := fun e => ha.ne' (congrFun e 0)
  obtain ⟨w, hi⟩ := Cloud.isolated_right (x := y) (U := []) (V := [0,a])
    (by simp [ha.trans hy, hy])
  have hn : ([] ++ [0,a]).Nodup := by simp [ha'.symm]
  have hd : [y,y].Disjoint [0,a] := hi.replicate_disjoint hn.disjoint 2
  have hr : Resolved U ν z [0,a] [y,y] :=
    (resolved_one_at h hi hn 2).comm_at h hd
  refine hr.tendsto_joint_at h hd.symm (A := fun p : Point 2 × Point 2 => [p.1,p.2])
    (B := fun _ => [y,y]) ?_ ?_
  · intro δ hδ
    filter_upwards [Metric.tendsto_nhds.mp (continuous_fst.tendsto ((0 : Point 2),a)) _ hδ,
      Metric.tendsto_nhds.mp (continuous_snd.tendsto ((0 : Point 2),a)) _ hδ] with p hp hq
    exact List.Forall₂.cons hp (List.Forall₂.cons hq List.Forall₂.nil)
  · exact fun _ hδ => Eventually.of_forall fun _ => Close.refl hδ _

theorem response_three_continuous_at (h : SampleAt ν S z μ Γ U)
    (ha : 0 < a 0) (hy : a 0 < y 0)
    {B : ℝ} (hB : 0 < B) :
    ContinuousAt (fun p : Point 2 × Point 2 => responseAt U ν z Γ B [p.1] [] [p.2] [y,y])
      (0,a) := by
  have hz : 0 ≠ y := fun e => (ha.trans hy).ne (congrFun e 0)
  have hne : a ≠ y := fun e => hy.ne (congrFun e 0)
  have h₁ : ContinuousAt (fun p : Point 2 × Point 2 => joint U ν z [p.1] [y]) (0,a) :=
    (joint_pair_continuous h hz).tendsto.comp (continuous_fst.tendsto ((0 : Point 2),a))
  have h₂ : ContinuousAt (fun p : Point 2 × Point 2 => joint U ν z [p.2] [y]) (0,a) :=
    (joint_pair_continuous h hne).tendsto.comp (continuous_snd.tendsto ((0 : Point 2),a))
  have he : ∀ᶠ p : Point 2 × Point 2 in 𝓝 (0,a), p.2 ≠ y :=
    (continuous_snd.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hne
  have hf := Γ.pos hB
  refine ((((h₁.const_mul 2).mul h₂).add (joint_four_continuous h ha hy)).div_const
    (8 * Γ.rate B ^ 2)).congr ?_
  filter_upwards [he] with p hp
  rw [div_eq_iff (by positivity : 8 * Γ.rate B ^ 2 ≠ 0), mul_comm (responseAt ..),
    response_three_at U h.toSeparatedBound Γ hp hB]
  rfl

theorem moving_lower_charge_at (h : SampleAt ν S z μ Γ U) {K : ℝ} (hK : 0 < K)
    (hne : a ≠ y) (hy : y ≠ 0) :
    Tendsto (fun p : Point 2 × Point 2 =>
      2 * legAt U ν z Γ y p.1 * joint U ν z [p.2] [y] -
        2 * Γ.kernel 0 y * joint U ν z [a] [y] * legAt U ν z Γ tip p.1)
      (approach Γ K ×ˢ 𝓝 a) (𝓝 0) := by
  let L := approach Γ K ×ˢ 𝓝 a
  have h₁ : Tendsto Prod.fst L (approach Γ K) := tendsto_fst
  have h₂ : Tendsto Prod.snd L (𝓝 a) := tendsto_snd
  have ht := ((joint_pair_continuous h hne).tendsto.comp h₂).sub_const (joint U ν z [a] [y])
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

theorem response_three_continuous (h : Sample ν S z μ Δ U)
    (ha : 0 < a 0) (hy : a 0 < y 0)
    {B : ℝ} (hB : 0 < B) :
    ContinuousAt (fun p : Point 2 × Point 2 => response U ν z Δ B [p.1] [] [p.2] [y,y])
      (0,a) :=
  response_three_continuous_at h.general ha hy hB

theorem moving_lower_charge (h : Sample ν S z μ Δ U)
    (hne : a ≠ y) (hy : y ≠ 0) :
    Tendsto (fun p : Point 2 × Point 2 =>
      2 * leg U ν z Δ y p.1 * joint U ν z [p.2] [y] -
        2 * powerKernel Δ 0 y * joint U ν z [a] [y] * leg U ν z Δ tip p.1)
      ((𝓝[≠] 0) ×ˢ 𝓝 a) (𝓝 0) := by
  have ht := moving_lower_charge_at h.general (by norm_num : (0 : ℝ) < 16) hne hy
  rw [approach_power h.toRegular] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
