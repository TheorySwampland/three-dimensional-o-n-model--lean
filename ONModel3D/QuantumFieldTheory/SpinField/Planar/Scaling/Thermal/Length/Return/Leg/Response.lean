module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Three

/-! Joint continuity gives continuity of both normalized exterior responses. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Filter Collision QFTInfra.Foundation
open FirstZero.Return (Tail)
open Collision.Ring (Gauge)
open scoped Topology
open Cloud (Close)

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Gauge} {U : Tail} {a y : Point 2}

theorem response_three_at (U : Tail) (h : SeparatedBound ν z U) (Γ : Ring.Gauge)
    (hne : a ≠ y) {B : ℝ} (hB : 0 < B) (P N : List (Point 2)) :
    (8 * Γ.rate B ^ 2) * responseAt U ν z Γ B P N [a] [y,y] =
      2 * joint U ν z P (N ++ [y]) * joint U ν z [a] [y] + joint U ν z (P ++ [a]) (N ++ [y,y]) := by
  have hz (i j : ℕ) (hij : i ≠ j) :
      joint U ν z (List.replicate i a) (List.replicate j y) = 0 := by
    refine joint_unbalanced_sep U h ?_ (by simpa only [List.length_replicate] using hij)
    intro x hx hy
    exact hne ((List.eq_of_mem_replicate hx).symm.trans (List.eq_of_mem_replicate hy))
  have he := Collision.Odd.blend_replicate (joint U ν z) P N [] [] a y 1 (1 + 1)
  rw [Collision.Odd.repeated_active_of_replicate _ _ _ _ _ hz] at he
  norm_num [Finset.sum_range_succ, joint_vacuum_sep U h, Nat.choose] at he
  rw [responseAt, he, Collision.Odd.normalAt]
  have hf := Γ.pos hB
  norm_num
  field_simp

theorem response_one_continuous_at (h : SampleAt ν S z μ Γ U)
    (B : ℝ) (ha : a ≠ 0) :
    ContinuousAt (fun p : Point 2 × Point 2 =>
      responseAt U ν z Γ B [p.1] [] [] [p.2]) (0,a) := by
  have hk : ContinuousAt (fun p : Point 2 × Point 2 => Γ.kernel p.1 p.2) (0,a) :=
    (h.control.continuous (radius_pos (sub_ne_zero.mpr ha.symm))).comp
      (f := fun p : Point 2 × Point 2 => Critical.Interaction.radius (p.1 - p.2))
      (x := (0,a)) (radius_continuous.comp (continuous_fst.sub continuous_snd)).continuousAt
  have he : ∀ᶠ p : Point 2 × Point 2 in 𝓝 (0,a), p.1 ≠ p.2 :=
    (continuous_fst.continuousAt.ne_iff_eventually_ne continuous_snd.continuousAt).mp ha.symm
  refine (hk.div_const (2 * Γ.rate B)).congr ?_
  filter_upwards [he] with p hp
  rw [response_one_at U h.toSeparatedBound Γ, List.nil_append, h.joint_pair hp]

theorem joint_pair_continuous_at (h : SampleAt ν S z μ Γ U)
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
    (joint_pair_continuous_at h hz).tendsto.comp (continuous_fst.tendsto ((0 : Point 2),a))
  have h₂ : ContinuousAt (fun p : Point 2 × Point 2 => joint U ν z [p.2] [y]) (0,a) :=
    (joint_pair_continuous_at h hne).tendsto.comp (continuous_snd.tendsto ((0 : Point 2),a))
  have he : ∀ᶠ p : Point 2 × Point 2 in 𝓝 (0,a), p.2 ≠ y :=
    (continuous_snd.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hne
  have hf := Γ.pos hB
  refine ((((h₁.const_mul 2).mul h₂).add (joint_four_continuous h ha hy)).div_const
    (8 * Γ.rate B ^ 2)).congr ?_
  filter_upwards [he] with p hp
  rw [div_eq_iff (by positivity : 8 * Γ.rate B ^ 2 ≠ 0), mul_comm (responseAt ..),
    response_three_at U h.toSeparatedBound Γ hp hB]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg
