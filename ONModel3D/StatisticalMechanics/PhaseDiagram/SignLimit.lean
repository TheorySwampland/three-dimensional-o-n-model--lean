module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.SignTest
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Isotropic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Constructions.Projective

/-! Zero mean at every observed site forces internal orthogonal invariance
for any local limit of volumes with a common aligned direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Sign

open scoped NNReal

variable {N : ℕ+} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem ext_of_lipschitz
    (h : ∀ (S : Finset Site) (F : C(Pattern N S,ℝ)) (L : ℝ≥0), LipschitzWith L F →
      readings μ (observe F) = readings ν (observe F)) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  let P (I : Finset Site) := ν.toMeasure.map (I.restrict (π := fun _ => Spin N))
  have hν : IsProjectiveLimit (α := fun _ : Site => Spin N) ν.toMeasure P := fun _ => rfl
  refine IsProjectiveLimit.unique ?_ hν
  intro S
  let r := S.restrict (π := fun _ => Spin N)
  have hr : Measurable r := Measurable.of_eval fun _ => measurable_pi_apply _
  let a := μ.map r
  let b := ν.map r
  have ht : Tendsto (fun _ : ℕ => a) atTop (𝓝 b) := by
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    rintro f _ ⟨L,hf⟩
    have he : (∫ x, f x ∂a.toMeasure) = ∫ x, f x ∂b.toMeasure := by
      simp only [a,b,ProbabilityMeasure.toMeasure_map,integral_map hr.aemeasurable
        hf.continuous.aestronglyMeasurable]
      exact h S ⟨_,hf.continuous⟩ L hf
    rw [← he]
    exact tendsto_const_nhds
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique tendsto_const_nhds ht)

theorem isotropic_of_mirror (h : ∀ u : Spin N, rotateLaw (mirror u) ν = ν) : IsIsotropic ν := by
  have h1 : rotateLaw (1 : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) ν = ν := by
    simpa only [spinAction,inv_one,map_one] using rotateLaw_identity ν
  have hv (v : SpinSpace N) : rotateLaw (ℝ ∙ v)ᗮ.reflection ν = ν := by
    by_cases hz : v = 0
    · have he : (ℝ ∙ v)ᗮ.reflection = 1 := by
        apply LinearIsometryEquiv.ext
        intro y
        exact (Submodule.reflection_eq_self_iff y).mpr (by simp [hz])
      rw [he,h1]
    · let u : Spin N := ⟨‖v‖⁻¹ • v,by
        rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩
      have hu : ℝ ∙ u.val = ℝ ∙ v := Submodule.span_singleton_smul_eq
        (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hz))) v
      have he : mirror u = (ℝ ∙ v)ᗮ.reflection :=
        congrArg (fun K : Submodule ℝ (SpinSpace N) => Kᗮ.reflection) hu
      rw [← he,h]
  intro U
  obtain ⟨l,hl,rfl⟩ := U.reflections_generate_dim
  clear hl
  induction l with
  | nil => exact h1
  | cons v l ih =>
    rw [List.map_cons,List.prod_cons]
    exact (rotateLaw_trans _ (ℝ ∙ v)ᗮ.reflection ν).symm.trans
      ((congrArg (rotateLaw (ℝ ∙ v)ᗮ.reflection) ih).trans (hv v))

variable {ι : Type*} {l : Filter ι} [l.NeBot] {t : ι → ℝ}
  {Ω : ι → Finset Site} {σ : ι → SpinConfiguration N}

theorem mirror_of_limit (u : Spin N) (hb : ∀ᶠ i in l, 0 ≤ t i)
    (hs : ∀ᶠ i in l, ∀ x, 0 ≤ height u (σ i x))
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i)
    (ht : Tendsto (fun i => updateLaw (t i) (Ω i) (σ i)) l (𝓝 ν))
    (hm : ∀ x, ⟪u.val,magnetization (translate x ν)⟫_ℝ = 0) :
    rotateLaw (mirror u) ν = ν := by
  apply ext_of_lipschitz
  intro S F L hf
  let P := fun ρ => |readings (rotateLaw (mirror u) ρ) (observe F) - readings ρ (observe F)|
  let Q := fun ρ => 2 * L * readings ρ (observe (heightSum u S))
  have hc (G : C(Pattern N S,ℝ)) : Continuous fun ρ => readings ρ (observe G) :=
    ProbabilityMeasure.continuous_integral_continuousMap _
  have hp : Continuous P := (((hc F).comp (continuous_rotateLaw _)).sub (hc F)).abs
  have hq : Continuous Q := continuous_const.mul (hc _)
  have h : P ν ≤ Q ν := by
    apply (isClosed_le hp hq).mem_of_tendsto ht
    filter_upwards [hb,hs,hΩ S] with i hi hσ hi'
    exact reading_mirror_bound hi hσ hi' hf
  simpa only [P,Q,readings_heightSum,hm,Finset.sum_const_zero,mul_zero,abs_nonpos_iff,sub_eq_zero]
    using h

theorem isotropic_of_aligned (a : Spin N) (hb : ∀ᶠ i in l, 0 ≤ t i)
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i)
    (ht : Tendsto (fun i => updateLaw (t i) (Ω i) (fun _ => a)) l (𝓝 ν))
    (hm : ∀ x, magnetization (translate x ν) = 0) : IsIsotropic ν := by
  apply isotropic_of_mirror
  intro u
  have h (w : Spin N) (hw : 0 ≤ height w a) : rotateLaw (mirror w) ν = ν :=
    mirror_of_limit w hb (σ := fun _ _ => a) (Eventually.of_forall fun _ _ => hw)
      hΩ ht (fun x => by rw [hm,inner_zero_right])
  rcases le_total 0 (height u a) with hu | hu
  · exact h u hu
  · let w : Spin N := ⟨-u.val,by
      rw [Metric.mem_sphere,dist_zero_right,norm_neg,norm_eq_of_mem_sphere]⟩
    have he : ℝ ∙ w.val = ℝ ∙ u.val := by
      change ℝ ∙ (-u.val) = _
      rw [← neg_one_smul ℝ u.val,Submodule.span_singleton_smul_eq (isUnit_neg_one)]
    have hw : height w a = -height u a := inner_neg_left _ _
    have hr := h w (by rw [hw]; exact neg_nonneg.mpr hu)
    have hh : mirror w = mirror u :=
      congrArg (fun K : Submodule ℝ (SpinSpace N) => Kᗮ.reflection) he
    rwa [hh] at hr

end Sign

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
