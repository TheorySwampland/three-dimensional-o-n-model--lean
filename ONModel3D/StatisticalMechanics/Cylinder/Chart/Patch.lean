module

public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Weight
import Mathlib.Tactic

/-! A fixed neighborhood on which ordered rotation coordinates are injective and the density is bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart

open MeasureTheory Set Filter Rotor
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+}

open Direction
open scoped NNReal

structure Patch (N : ℕ+) (t : ℝ) : Prop where
  pos : 0 < t
  high : ∀ a : Field N, a ∈ Metric.ball 0 t → 1 / 2 < (point 1 a).val 0
  bound : ∀ a : Field N, a ∈ Metric.ball 0 t → weight a < 2
  close : ∀ a : Field N, a ∈ Metric.ball 0 t → ∀ b : Field N, b ∈ Metric.ball 0 t →
    ‖projected a - projected b - (a - b)‖ ≤ 1 / 2 * ‖a - b‖

theorem exists_patch (N : ℕ+) : ∃ t : ℝ, Patch N t := by
  have hc : Continuous (fun a : Field N => (point 1 a).val 0) :=
    (PiLp.continuous_apply 2 _ (0 : Fin N)).comp (continuous_subtypeVal.comp (continuous_point N 1))
  have hh : ∀ᶠ a : Field N in 𝓝 0, 1 / 2 < (point 1 a).val 0 :=
    hc.continuousAt.eventually_const_lt (by simp [point_zero, north_apply]; norm_num)
  have hw : ∀ᶠ a : Field N in 𝓝 0, weight a < 2 :=
    (continuousAt_weight N).eventually_lt_const (by rw [weight_zero]; norm_num)
  obtain ⟨s, hs, hf⟩ := (projected_strict N).approximates_deriv_on_nhds
    (c := (1 / 2 : ℝ≥0)) (.inr (by norm_num))
  obtain ⟨t, ht, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hh hw) hs)
  refine ⟨t, ht, fun _ h => (hb h).1.1, fun _ h => (hb h).1.2, ?_⟩
  intro a ha b hb'
  simpa using hf a (hb ha).2 b (hb hb').2

variable {t : ℝ}

theorem Patch.half (h : Patch N t) : MapsTo (point 1) (Metric.ball 0 t) (upper N) :=
  fun a ha => (by norm_num : (0:ℝ) < 1 / 2).trans (h.high a ha)

theorem Patch.lower (h : Patch N t) {a b : Field N}
    (ha : a ∈ Metric.ball 0 t) (hb : b ∈ Metric.ball 0 t) :
    ‖a - b‖ ≤ 2 * ‖projected a - projected b‖ := by
  have he := norm_sub_norm_le (a - b) (projected a - projected b)
  rw [norm_sub_rev (a - b)] at he
  linarith [h.close a ha b hb]

theorem Patch.injective (h : Patch N t) :
    InjOn (projected (N := N)) (Metric.ball 0 t) := by
  intro a ha b hb he
  have hu := h.lower ha hb
  rw [he, sub_self, norm_zero, mul_zero] at hu
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hu)

theorem projected_nhds (N : ℕ+) (ht : 0 < t) :
    projected '' Metric.ball (0 : Field N) t ∈ 𝓝 0 := by
  have hm := HasStrictFDerivAt.map_nhds_eq_of_equiv
    (f' := ContinuousLinearEquiv.refl ℝ (Field N)) (projected_strict N)
  rw [projected_zero] at hm
  rw [← hm]
  exact image_mem_map (Metric.ball_mem_nhds _ ht)

theorem Patch.image_nhds (h : Patch N t) :
    point 1 '' Metric.ball (0 : Field N) t ∈ 𝓝 (north N) := by
  have hn : north N ∈ upper N := by simp [upper, north_apply]
  have hc : IsOpen (upper N) := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ (0 : Fin N)).comp continuous_subtypeVal)
  have hm : projected '' Metric.ball (0 : Field N) t ∈ 𝓝 (ratio (north N)) := by
    rw [ratio_north]
    exact projected_nhds N h.pos
  rw [image_as_ray h.half]
  exact mem_of_superset (inter_mem (hc.mem_nhds hn) ((continuousAt_ratio hn).preimage_mem_nhds hm))
    fun s hs => ⟨ratio s, hs.2, ray_ratio hs.1⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart
end
