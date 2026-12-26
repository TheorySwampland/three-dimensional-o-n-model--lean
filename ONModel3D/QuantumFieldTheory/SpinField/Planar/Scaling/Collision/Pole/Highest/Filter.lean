module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! The offset shell approaches the origin from the positive side of
the first coordinate. The remote radius tends to infinity at each
fixed inner point, so a limit independent of the radius descends to
the inner filter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter QFTInfra.Foundation
open scoped Topology

theorem inward_shell {ι : Type*} {L : Filter ι} {Δ : ℝ} {r : ι → ℝ} {x : ι → Point 2}
    (hr : Tendsto r L (𝓝[>] 0))
    (hx : ∀ᶠ a in L, x a ∈ (Ring.shell Δ 0 tip (r a)).region) : Tendsto x L inward := by
  have hp : ∀ᶠ a in L, 0 < r a := hr.eventually self_mem_nhdsWithin
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro ε hε
    filter_upwards [hp, hx, (hr.mono_right nhdsWithin_le_nhds).eventually_lt_const
      (half_pos hε)] with a ha hi hs
    rw [dist_comm]
    linarith only [hε, hs, (Ring.shell_dist tip_norm ha hi).2]
  · filter_upwards [hp, hx] with a ha hi
    change 0 < x a 0
    change dist (x a) (0 + r a • tip) ≤ 2 * (r a / 16) at hi
    rw [zero_add, dist_eq_norm] at hi
    have hc := (norm_le_pi_norm (x a - r a • tip) 0).trans hi
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tip_apply, mul_one, Real.norm_eq_abs] at hc
    linarith only [ha, (abs_le.mp hc).1]

theorem inward_le : inward ≤ 𝓝[≠] (0 : Point 2) := by
  refine nhdsWithin_mono _ ?_
  intro x hx
  change 0 < x 0 at hx
  change x ≠ 0
  rintro rfl
  exact lt_irrefl _ hx

theorem cone_le : cone ≤ outside := by
  unfold cone outside
  intro s hs
  exact (mem_curry_iff.mp hs).filter_mono inward_le

instance : inward.NeBot := by
  have ht : Tendsto (fun r : ℝ => r • tip) (𝓝[>] 0) inward := by
    refine inward_shell (Δ := 1) (r := id) tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    change dist (r • tip) (0 + r • tip) ≤ 2 * (r / 16)
    rw [zero_add, dist_self]
    positivity
  exact ht.neBot

instance : cone.NeBot := by
  refine neBot_iff.mpr fun h => ?_
  have he : ∀ᶠ _ in cone, False := eventually_false_iff_eq_bot.mpr h
  obtain ⟨_, hf⟩ := (eventually_curry_iff.mp he).exists
  exact hf.exists.choose_spec

instance : outside.NeBot := neBot_of_le cone_le

theorem cone_fst : Tendsto Prod.fst cone inward :=
  tendsto_fst.mono_left curry_le_prod

theorem cone_snd : Tendsto Prod.snd cone atTop :=
  tendsto_snd.mono_left curry_le_prod

theorem outside_fst : Tendsto Prod.fst outside (𝓝[≠] (0 : Point 2)) :=
  tendsto_fst.mono_left curry_le_prod

theorem outside_snd : Tendsto Prod.snd outside atTop :=
  tendsto_snd.mono_left curry_le_prod

theorem inward_coord {c : ℝ} (hc : 0 < c) : ∀ᶠ v in inward, 0 < v 0 ∧ v 0 < c := by
  have ht : Tendsto (fun v : Point 2 => v 0) inward (𝓝 0) :=
    ((continuous_apply 0).tendsto (0 : Point 2)).mono_left nhdsWithin_le_nhds
  exact Eventually.and self_mem_nhdsWithin (ht.eventually_lt_const hc)

theorem cone_coord : ∀ᶠ a in cone, 0 < a.1 0 ∧ a.1 0 < 1/4 :=
  cone_fst.eventually (inward_coord (by norm_num : (0 : ℝ) < 1/4))

theorem tendsto_of_cone {f : Point 2 → ℝ} {c : ℝ}
    (ht : Tendsto (fun a : Point 2 × ℝ => f a.1) cone (𝓝 c)) : Tendsto f inward (𝓝 c) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun s hs => ?_
  exact (eventually_curry_iff.mp (ht.eventually hs)).mono fun _ h => h.exists.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
