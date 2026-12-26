module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Filter
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Ranked
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Result.Basic

/-! The local negative label carries the reciprocal covariance from
the origin. This normalizes its pairing with the origin to one and
makes its pairing with the opposite tip vanish. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter QFTInfra.Foundation
open Critical.Interaction (radius)
open List (replicate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {b : ℕ → ℝ}

private theorem cone_ends : ∀ᶠ a in cone, ∀ i, ends i ≠ a.1 := by
  have ht := cone_fst.mono_right inward_le
  filter_upwards [ht.eventually self_mem_nhdsWithin,
    (ht.mono_right nhdsWithin_le_nhds).eventually_ne tip_ne_zero.symm] with a ha he i
  cases i
  · exact he.symm
  · exact Ne.symm (show a.1 ≠ 0 from ha)

theorem high_result (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) :
    ∀ᶠ a in cone, Stable.Result (high ν z Δ a) := by
  filter_upwards [cone_ends, cone_snd.eventually (eventually_gt_atTop 0)] with a ha hr
  refine ranked_result h hg ends true (inv_pos.mpr (powerKernel_pos Δ (ha true))).le hr ?_ ha
  rintro (_ | _)
  · exact (remote_ne_tip _).symm
  · exact (remote_ne_zero _).symm

theorem high_far (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hb : CollisionLaw μ Δ b) (P : List Bool) {k : ℕ} (he : P.length = k) :
    Tendsto (fun a => high ν z Δ a P (replicate k true)) cone (𝓝 (b k : ℂ)) := by
  subst k
  unfold high
  exact tendsto_ranked_remote h hg hb ends true P (L := cone) (R := Prod.snd) (v := Prod.fst)
    (t := fun a => (powerKernel Δ 0 a.1)⁻¹) cone_snd

private theorem high_local (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (i : Bool) :
    (fun a => high ν z Δ a [i] [false]) =ᶠ[cone]
      fun a => (((powerKernel Δ 0 a.1)⁻¹ * powerKernel Δ (ends i) a.1 : ℝ) : ℂ) := by
  filter_upwards [cone_ends] with a ha
  simpa only [high, List.map_cons, List.map_nil, List.replicate_zero, pow_zero, div_one,
    Cloud.joint_pair h hg hu (ha i)] using
    ranked_local ν z Δ a.2 (powerKernel Δ 0 a.1)⁻¹ ends true a.1 [i] 0
      (show false ≠ true by decide)

theorem high_near (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) :
    Tendsto (fun a => high ν z Δ a [true] [false]) cone (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [high_local h hg hu true, cone_ends] with a ha he
  rw [ha, show ends true = 0 by rfl,
    inv_mul_cancel₀ (powerKernel_pos Δ (show 0 ≠ a.1 from he true)).ne', Complex.ofReal_one]

theorem tendsto_inv_origin {ι : Type*} {L : Filter ι} {v : ι → Point 2}
    (hΔ : 0 < Δ) (hv : Tendsto v L (𝓝 0)) :
    Tendsto (fun a => (powerKernel Δ 0 (v a))⁻¹) L (𝓝 0) := by
  have hd : 0 < 2 * Δ := by positivity
  have hr : Tendsto (fun a => radius (0 - v a)) L (𝓝 0) := by
    have ht := (radius_continuous.tendsto _).comp (hv.const_sub 0)
    simpa only [Function.comp_def, sub_zero, show radius 0 = 0 by simp [radius]] using ht
  have ht := hr.rpow_const (.inr hd.le)
  rw [Real.zero_rpow hd.ne'] at ht
  refine ht.congr fun a => ?_
  rw [powerKernel, neg_mul, Real.rpow_neg ((norm_nonneg _).trans (norm_le_radius _)), inv_inv]

theorem high_other (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) :
    Tendsto (fun a => high ν z Δ a [false] [false]) cone (𝓝 0) := by
  have hv : Tendsto Prod.fst cone (𝓝 0) := cone_fst.mono_right nhdsWithin_le_nhds
  have hp := tendsto_inv_origin (by linarith only [h.lower] : 0 < Δ) hv
  have ht : Tendsto (fun a => powerKernel Δ tip a.1) cone (𝓝 (powerKernel Δ tip 0)) :=
    ((radius_continuous.tendsto _).comp (hv.const_sub tip)).rpow_const
      (.inl (radius_pos (sub_ne_zero.mpr tip_ne_zero)).ne')
  have hc := (hp.mul ht).ofReal
  rw [zero_mul, Complex.ofReal_zero] at hc
  exact hc.congr' (high_local h hg hu false).symm

theorem high_pair (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (i j : Bool) :
    ∃ C : ℝ, ∀ᶠ a in cone, (high ν z Δ a [i] [j]).re ≤ C := by
  obtain ⟨c,hc⟩ : ∃ c : ℂ, Tendsto (fun a => high ν z Δ a [i] [j]) cone (𝓝 c) := by
    cases j
    · cases i
      · exact ⟨0, high_other h hg hu⟩
      · exact ⟨1, high_near h hg hu⟩
    · exact ⟨b 1, high_far h hg hb [i] (k := 1) rfl⟩
  exact ⟨c.re + 1, ((Complex.continuous_re.tendsto _).comp hc).eventually_le_const
    (lt_add_one _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
