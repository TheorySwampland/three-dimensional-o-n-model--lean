module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Dual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Pass from the dual unit ball to the actual pointwise wall
estimate. An additive positive regularization of the wall mass
allows null events to be treated without a support hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open Stress.Fixed.Construction (cubeWall)
open CenterPlane (observed_le dependsOn_of_observed)
variable {a A : ℝ} {k : ℕ} {S : Set Site} {Y : Wall.Observable}

theorem unit_event (h : ∀ F : Observable, UnitWall k F →
    |a * ∫ σ, F σ * Y σ ∂vacuum| ≤ A) (hs : S ⊆ (cubeWall k : Set Site))
    (E : Set (SpinConfiguration 2)) (he : MeasurableSet[CenterPlane.observed 2 S] E) :
    |a * ∫ σ in E, Y σ ∂vacuum| ≤ A * ∫ σ in E, density (4 * k) σ ∂vacuum := by
  let D := ∫ σ in E, density (4 * k) σ ∂vacuum
  have hD : 0 ≤ D := integral_nonneg (Source.density_nonneg _)
  have hb (ε : ℝ) (hε : 0 < ε) :
      |a * ∫ σ in E, Y σ ∂vacuum| ≤ A * (D + ε) := by
    have hu : 0 < D + ε := by positivity
    let F : Observable := E.indicator (fun _ => (D + ε)⁻¹)
    have hi (Z : Wall.Observable) : (∫ σ, F σ * Z σ ∂vacuum) =
        (D + ε)⁻¹ * ∫ σ in E, Z σ ∂vacuum := by
      rw [← integral_indicator he.1,← integral_const_mul]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      by_cases hσ : σ ∈ E <;> simp [F,hσ]
    have hf : IsBoundedObservable F := by
      refine ⟨measurable_const.indicator he.1, |(D + ε)⁻¹|, fun σ => ?_⟩
      by_cases hσ : σ ∈ E <;> simp [F,hσ]
    have hp (σ) : 0 ≤ F σ := Set.indicator_nonneg (fun _ _ => (inv_pos.mpr hu).le) σ
    have hd : DependsOn F S := dependsOn_of_observed (measurable_const.indicator he)
    have hn : (∫ σ, |F σ| * density (4 * k) σ ∂vacuum) ≤ 1 := by
      simp_rw [abs_of_nonneg (hp _)]
      rw [hi,inv_mul_le_iff₀ hu,mul_one]
      exact le_add_of_nonneg_right hε.le
    have hh := h F ⟨hf,hd.mono hs,hn⟩
    rw [hi,mul_left_comm,abs_mul,abs_of_pos (inv_pos.mpr hu),inv_mul_le_iff₀ hu,mul_comm (D + ε)] at hh
    exact hh
  have hl : Tendsto (fun ε : ℝ => A * (D + ε)) (𝓝[>] 0) (𝓝 (A * D)) := by
    have h₀ : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using (h₀.const_add D).const_mul A
  exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun _ hε => hb _ hε)


private theorem conditional_upper {U : Wall.Observable}
    (h : ∀ E, MeasurableSet[CenterPlane.observed 2 S] E →
      a * (∫ σ in E, Y σ ∂vacuum) ≤ A * ∫ σ in E, U σ ∂vacuum) :
    ∀ᵐ σ ∂vacuum, a * vacuum[⇑Y | CenterPlane.observed 2 S] σ ≤
      A * vacuum[⇑U | CenterPlane.observed 2 S] σ := by
  let q := CenterPlane.observed 2 S
  have hq := observed_le 2 S
  have hy : Integrable (fun σ => a * vacuum[⇑Y | q] σ) vacuum := integrable_condExp.const_mul _
  have hu : Integrable (fun σ => A * vacuum[⇑U | q] σ) vacuum := integrable_condExp.const_mul _
  have hym : StronglyMeasurable[q] (fun σ => a * vacuum[⇑Y | q] σ) :=
    stronglyMeasurable_const.mul stronglyMeasurable_condExp
  have hum : StronglyMeasurable[q] (fun σ => A * vacuum[⇑U | q] σ) :=
    stronglyMeasurable_const.mul stronglyMeasurable_condExp
  apply ae_of_ae_trim hq
  refine ae_le_of_forall_setIntegral_le (hy.trim hq hym) (hu.trim hq hum) ?_
  intro E he _
  rw [← setIntegral_trim hq hym he,← setIntegral_trim hq hum he,integral_const_mul,
    integral_const_mul,setIntegral_condExp hq (Wall.integrable Y) he,
    setIntegral_condExp hq (Wall.integrable U) he]
  exact h E he

theorem unit_conditional (h : ∀ F : Observable, UnitWall k F →
    |a * ∫ σ, F σ * Y σ ∂vacuum| ≤ A) (hs : S ⊆ (cubeWall k : Set Site)) :
    ∀ᵐ σ ∂vacuum, |a * vacuum[⇑Y | CenterPlane.observed 2 S] σ| ≤
      A * vacuum[⇑(density (4 * k)) | CenterPlane.observed 2 S] σ := by
  have hh := unit_event h hs
  have hu := conditional_upper (a := a) (Y := Y) (U := density (4 * k)) (S := S) (A := A)
    (fun E he => (le_abs_self _).trans (hh E he))
  have hl := conditional_upper (a := -a) (Y := Y) (U := density (4 * k)) (S := S) (A := A)
    (fun E he => by rw [neg_mul]; exact (neg_le_abs _).trans (hh E he))
  filter_upwards [hl,hu] with σ h₁ h₂
  rw [neg_mul] at h₁
  exact abs_le.mpr ⟨neg_le.mp h₁,h₂⟩

theorem Decay.wall_density [m.NeBot] (h : Decay l m N V d C L) (hs : 0 < s)
    {y : ℝ} (hy : 0 < y) (hL : L * s < y) (hw : Stable l m N V d s y) (ha : C < A) :
    ∀ᶠ ε in m, ∀ᶠ j in l, ∀ S ⊆ (cubeWall ⌊s * N j⌋₊ : Set Site),
      ∀ᵐ σ ∂vacuum, |y ^ (2 * d) * vacuum[⇑(V y ε j) | CenterPlane.observed 2 S] σ| ≤
        A * s ^ d * vacuum[⇑(density (4 * ⌊s * N j⌋₊)) | CenterPlane.observed 2 S] σ := by
  filter_upwards [h.uniform hs hy hL hw ha] with ε hε
  filter_upwards [hε] with j hj T hT
  exact unit_conditional (a := y ^ (2 * d)) (Y := V y ε j) hj hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
