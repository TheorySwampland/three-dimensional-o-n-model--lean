module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Compact
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! A test constant near each exceptional point still has an integrable
current pairing. A difference that vanishes there then gives flux balance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- Locally constant tests have integrable work even at the two exceptional points. -/
theorem current_integrable_of_const (V : Fin 3 → Point 2 → ℝ) (g : Point 2 → ℝ)
    (p q : Point 2) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hV : ∀ x, x ≠ p → x ≠ q → ∀ i, ContinuousAt (V i) x)
    (hp : ∃ c : ℝ, g =ᶠ[𝓝 p] fun _ => c) (hq : ∃ c : ℝ, g =ᶠ[𝓝 q] fun _ => c) :
    Integrable (current V g) := by
  unfold current
  refine integrable_finsetSum _ fun i _ => ?_
  let d (x : Point 2) := fderiv ℝ g x (Rotation.axis i)
  have hd : Continuous d := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc' : HasCompactSupport (fun x => V i x * d x) := (hc.fderiv_apply ℝ _).mul_left
  have hnear {x : Point 2} (h : ∃ c : ℝ, g =ᶠ[𝓝 x] fun _ => c) :
      ContinuousAt (fun y => V i y * d y) x := by
    obtain ⟨c,hc⟩ := h
    have hder : fderiv ℝ g =ᶠ[𝓝 x] (0 : Point 2 → Point 2 →L[ℝ] ℝ) := by
      simpa using hc.fderiv (𝕜 := ℝ)
    refine (continuousAt_const : ContinuousAt (fun _ : Point 2 => (0:ℝ)) x).congr_of_eventuallyEq ?_
    refine hder.mono fun y hy => ?_
    have he : fderiv ℝ g y = 0 := hy
    have hy' : d y = 0 := by
      dsimp only [d]
      rw [he,zero_apply]
    change V i y * d y = 0
    rw [hy',mul_zero]
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr fun x => ?_) hc'
  by_cases hx : x = p
  · subst x
    exact hnear hp
  by_cases hx' : x = q
  · subst x
    exact hnear hq
  exact (hV x hx hx' i).mul hd.continuousAt

/-- Splitting a test into two tests with the same local values preserves the total work. -/
theorem work_balance (V : Fin 3 → Point 2 → ℝ) (g u v : Point 2 → ℝ) (p q : Point 2)
    (hg : ContDiff ℝ 1 g) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hgc : HasCompactSupport g) (huc : HasCompactSupport u) (hvc : HasCompactSupport v)
    (hV : ∀ x, x ≠ p → x ≠ q → ∀ i, ContDiffAt ℝ 1 (V i) x)
    (hz : ∀ᵐ x : Point 2, x ≠ p → x ≠ q → (∑ i, fderiv ℝ (V i) x (Rotation.axis i)) = 0)
    (hup : ∃ c : ℝ, u =ᶠ[𝓝 p] fun _ => c) (huq : ∃ c : ℝ, u =ᶠ[𝓝 q] fun _ => c)
    (hvp : ∃ c : ℝ, v =ᶠ[𝓝 p] fun _ => c) (hvq : ∃ c : ℝ, v =ᶠ[𝓝 q] fun _ => c)
    (hp : (fun x => g x-u x-v x) =ᶠ[𝓝 p] fun _ => 0)
    (hq : (fun x => g x-u x-v x) =ᶠ[𝓝 q] fun _ => 0) :
    work V g = work V u + work V v := by
  let d := g-u-v
  have hd : ContDiff ℝ 1 d := (hg.sub hu).sub hv
  have hdc : HasCompactSupport d := (hgc.sub huc).sub hvc
  have hmp : p ∉ tsupport d := notMem_tsupport_iff_eventuallyEq.mpr hp
  have hmq : q ∉ tsupport d := notMem_tsupport_iff_eventuallyEq.mpr hq
  have hsep {x : Point 2} (hx : x ∈ tsupport d) : x ≠ p ∧ x ≠ q := by
    constructor
    · rintro rfl
      exact hmp hx
    · rintro rfl
      exact hmq hx
  have hzero := work_zero V d hd hdc (fun x hx => hV x (hsep hx).1 (hsep hx).2)
    (hz.mono fun x hx hs => hx (hsep hs).1 (hsep hs).2)
  have hconst {x : Point 2} (hu' : ∃ a : ℝ, u =ᶠ[𝓝 x] fun _ => a)
      (hv' : ∃ b : ℝ, v =ᶠ[𝓝 x] fun _ => b) (hz' : d =ᶠ[𝓝 x] fun _ => 0) :
      ∃ c : ℝ, g =ᶠ[𝓝 x] fun _ => c := by
    obtain ⟨a,ha⟩ := hu'
    obtain ⟨b,hb⟩ := hv'
    refine ⟨a+b,?_⟩
    filter_upwards [ha,hb,hz'] with y hyu hyv hy
    change g y-u y-v y = 0 at hy
    change u y = a at hyu
    change v y = b at hyv
    rw [hyu,hyv,sub_sub] at hy
    exact sub_eq_zero.mp hy
  have hcont (x : Point 2) (hxp : x ≠ p) (hxq : x ≠ q) (i : Fin 3) :
      ContinuousAt (V i) x := (hV x hxp hxq i).continuousAt
  have hgi := current_integrable_of_const V g p q hg hgc hcont
    (hconst hup hvp hp) (hconst huq hvq hq)
  have hui := current_integrable_of_const V u p q hu huc hcont hup huq
  have hvi := current_integrable_of_const V v p q hv hvc hcont hvp hvq
  have he (x : Point 2) : current V d x = current V g x-current V u x-current V v x := by
    have hg' := hg.differentiable one_ne_zero x
    have hu' := hu.differentiable one_ne_zero x
    have hv' := hv.differentiable one_ne_zero x
    simp only [current, d, fderiv_sub (hg'.sub hu') hv', fderiv_sub hg' hu', sub_apply,
      mul_sub, Finset.sum_sub_distrib]
  unfold work at hzero ⊢
  simp_rw [he] at hzero
  have hl := (integral_sub (hgi.sub hui) hvi).symm.trans hzero
  have hgu : (∫ x, (current V g-current V u) x) =
      (∫ x, current V g x) - ∫ x, current V u x := integral_sub hgi hui
  rw [hgu,sub_sub] at hl
  exact sub_eq_zero.mp hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
