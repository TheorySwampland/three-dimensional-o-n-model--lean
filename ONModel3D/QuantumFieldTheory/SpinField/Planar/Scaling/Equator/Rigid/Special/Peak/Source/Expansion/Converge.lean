module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Taylor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform quadratic remainders identify every cluster point of the derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Real Filter
open scoped Topology

variable {K L t : ℝ} {f g : ℝ → ℝ}

private theorem from_bound {a : ℝ}
    (hs : ∀ t : ℝ, |t| ≤ 1/2 → |g t-g 0-a*t| ≤ K*t^2) : HasDerivAt g a 0 := by
  rw [hasDerivAt_iff_tendsto]
  have ht : Tendsto (fun t : ℝ => K*|t|) (𝓝 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
    simpa only [abs_zero,mul_zero] using hi.abs.const_mul K
  refine squeeze_zero' (Eventually.of_forall (fun t => by positivity)) ?_ ht
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/2)] with t ht'
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht'
  rw [sub_zero,smul_eq_mul,mul_comm t,Real.norm_eq_abs,Real.norm_eq_abs]
  by_cases hn : t = 0
  · simp [hn]
  have he := hs t ht'.le
  rw [← sq_abs] at he
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ |t|⁻¹)).trans_eq (by field_simp)

theorem Taylor.limit {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℝ → ℝ}
    (ht : ∀ᶠ i in l, Taylor K (f i))
    (hs : ∀ t : ℝ, |t| ≤ 1/2 → Tendsto (fun i => f i t) l (𝓝 (g t))) :
    Taylor K g ∧ Tendsto (fun i => deriv (f i) 0) l (𝓝 (deriv g 0)) := by
  let D i := deriv (f i) 0
  have hb : ∀ᶠ i in l, D i ∈ Set.Icc (-K) K :=
    ht.mono fun _ h => abs_le.mp h.2.1

  have he (a : ℝ) (ha : MapClusterPt a l D) :
      ∀ t : ℝ, |t| ≤ 1/2 → |g t-g 0-a*t| ≤ K*t^2 := by
    let L := comap D (𝓝 a) ⊓ l
    have : L.NeBot := neBot_inf_comap_iff_map'.mpr ha
    have hd : Tendsto D L (𝓝 a) := tendsto_iff_comap.mpr inf_le_left
    have hL : L ≤ l := inf_le_right
    intro t h
    exact le_of_tendsto ((((hs t h).sub (hs 0 (by norm_num))).mono_left hL).sub
      (hd.mul_const t)).abs ((ht.filter_mono hL).mono fun _ h₁ => h₁.2.2 t h)
  refine ⟨?_,isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hb
    (fun a _ h => (from_bound (he a h)).deriv.symm)⟩
  obtain ⟨a,ha,hc⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently hb.frequently
  have hd := from_bound (he a hc)
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv]
  exact ⟨abs_le.mpr ha,he a hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
