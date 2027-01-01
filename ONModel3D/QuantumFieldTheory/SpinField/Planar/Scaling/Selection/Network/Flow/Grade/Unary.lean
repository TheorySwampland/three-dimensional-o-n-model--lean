module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Arithmetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Power.Exponential
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! An analytic scalar substitution commutes with taking a nilpotent sample whenever the underlying scalar has the prescribed reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Filter MvPowerSeries
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short
open scoped Topology

variable {σ ι J : Type} [Fintype ι] [DecidableEq ι] [CommRing J] [Algebra ℝ J]
    {t : MvPowerSeries σ ℝ} {f : (ι → ℝ) → ℝ} {g : ℝ → ℝ}

theorem divide {c : ℝ} (hg : AnalyticAt ℝ g c) :
    ∃ h : ℝ → ℝ, AnalyticAt ℝ h c ∧
      g =ᶠ[𝓝 c] fun x => g c + (x-c) * h x := by
  have ht : AnalyticAt ℝ (fun y => g (c+y)) 0 :=
    hg.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero c)
  obtain ⟨v,hv,he⟩ := ht.exists_eventuallyEq_sum_add_pow_mul 1
  have hh : AnalyticAt ℝ (fun x => x-c) c := analyticAt_id.sub analyticAt_const
  refine ⟨fun x => v (x-c),hv.comp_of_eq hh (sub_self c),?_⟩
  have hu : Tendsto (fun x => x-c) (𝓝 c) (𝓝 0) := by
    simpa only [sub_self] using hh.continuousAt.tendsto
  filter_upwards [hu.eventually he] with y hy
  simpa [smul_eq_mul,iteratedDeriv_zero] using hy

theorem unary (φ : MvPowerSeries σ ℝ →ₐ[ℝ] J) (ψ : MvPowerSeries ι ℝ →ₐ[ℝ] J)
    (hf : AnalyticAt ℝ f 0) (h₀ : f 0 = constantCoeff t) (he : φ t = ψ (Germ.formal f))
    {n : ℕ} (hn : (φ t - algebraMap ℝ J (constantCoeff t)) ^ n = 0)
    (hg : AnalyticAt ℝ g (constantCoeff t)) :
    φ (Power.lift t g) = ψ (Germ.formal (g ∘ f)) := by
  let c := constantCoeff t
  let d := φ t - algebraMap ℝ J c
  have aux (m : ℕ) (a : J) (ha : a * d ^ m = 0)
      (g : ℝ → ℝ) (hg : AnalyticAt ℝ g c) :
      a * φ (Power.lift t g) = a * ψ (Germ.formal (g ∘ f)) := by
    induction m generalizing a g with
    | zero =>
      rw [pow_zero,mul_one] at ha
      rw [ha,zero_mul,zero_mul]
    | succ m ih =>
      obtain ⟨h,hh,hs⟩ := divide hg
      have hi := ih (a*d) (by rw [mul_assoc,← pow_succ']; exact ha) h hh
      have ht : Tendsto f (𝓝 0) (𝓝 c) := by rw [show c = f 0 from h₀.symm]; exact hf.continuousAt.tendsto
      have ht' := Germ.congr (hs.comp_tendsto ht)
      have hc (x : ℝ) : Germ.formal (fun _ : ι → ℝ => x) = C x :=
        (Germ.realized analyticAt_const).unique (Reference.Substitution.Realizes.const x)
      have hj : AnalyticAt ℝ (fun x => x-c) c := analyticAt_id.sub analyticAt_const
      have hk : AnalyticAt ℝ (fun x => f x-c) 0 := hf.sub analyticAt_const
      have hh' := hh.comp_of_eq hf h₀
      rw [Power.congr t hs,Power.add t (g := fun x => (x-c)*h x) analyticAt_const (hj.mul hh),
        Power.mul t hj hh,Power.sub t (f := fun x => x) analyticAt_id analyticAt_const,
        Power.identity,Power.of_const,Power.of_const,ht']
      change a * φ (C (g c) + (t - C c) * Power.lift t h) =
        a * ψ (Germ.formal (fun z => g c + (f z-c) * (h ∘ f) z))
      rw [Germ.formal_add (g := fun z => (f z-c) * (h ∘ f) z) analyticAt_const (hk.mul hh'),Germ.formal_mul hk hh',
        Germ.formal_sub hf analyticAt_const,hc,hc]
      simp only [map_add,map_mul,map_sub,← he,c_eq_algebraMap,AlgHom.commutes]
      rw [mul_add,mul_add,← mul_assoc a _ (φ _),← mul_assoc a _ (ψ _)]
      exact congrArg (_ + ·) hi
  simpa only [one_mul] using aux n 1 (by rw [one_mul]; exact hn) g hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
