module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel

/-! Continuous coordinate derivatives on an open set. The variables are
a finite family of continuous linear coordinates resolving the identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux

open Function Filter
open scoped Topology

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {D : I → E → ℝ} {U : Set E}

/-- Activate a finite subset of the coordinates. -/
private theorem partial_sum (b : I → E) (p : I → E →L[ℝ] ℝ) (ho : IsOpen U)
    (hd : ∀ i, ∀ x ∈ U, HasDerivAt (fun t : ℝ => f (x + t • b i)) (D i x) 0)
    (hc : ∀ i, ∀ x ∈ U, ContinuousAt (D i) x) (J : Finset I) :
    ∀ a x : E, a + ∑ i ∈ J, p i x • b i ∈ U →
      HasFDerivAt (fun y => f (a + ∑ i ∈ J, p i y • b i))
        (∑ i ∈ J, D i (a + ∑ k ∈ J, p k x • b k) • p i) x := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    intro a x _
    simpa using hasFDerivAt_const (𝕜 := ℝ) (f a) x
  | @insert k J hk ih =>
    intro a x hx
    let q (s : ℝ) (y : E) := a + s • b k + ∑ i ∈ J, p i y • b i
    have hq : Continuous (uncurry q) := (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_finsetSum _ fun i _ => ((p i).continuous.comp continuous_snd).smul continuous_const)
    have he (y : E) : a + ∑ i ∈ insert k J, p i y • b i = q (p k y) y := by
      rw [Finset.sum_insert hk,← add_assoc]
    rw [he] at hx
    let g₁ (s : ℝ) (y : E) := ContinuousLinearMap.toSpanSingleton ℝ (D k (q s y))
    let g₂ (s : ℝ) (y : E) := ∑ i ∈ J, D i (q s y) • p i
    have hp : ∀ᶠ u in 𝓝 (p k x,x), q u.1 u.2 ∈ U := hq.continuousAt.eventually (ho.mem_nhds hx)
    have h₁ : ∀ᶠ u in 𝓝 (p k x,x), HasFDerivAt (fun s => f (q s u.2)) (g₁ u.1 u.2) u.1 := by
      filter_upwards [hp] with u hu
      have h := (hd k _ hu).scomp_of_eq u.1 ((hasDerivAt_id' u.1).sub_const u.1) (by simp)
      rw [one_smul] at h
      refine (h.congr_of_eventuallyEq (f₁ := fun s => f (q s u.2)) (.of_forall fun s => ?_)).hasFDerivAt
      dsimp only [Function.comp_apply,q]
      rw [sub_smul]
      congr 1
      abel

    have h₂ : ∀ᶠ u in 𝓝 (p k x,x), HasFDerivAt (fun y => f (q u.1 y)) (g₂ u.1 u.2) u.2 :=
      hp.mono fun u hu => ih (a + u.1 • b k) u.2 hu
    have c₁ : ContinuousAt (uncurry g₁) (p k x,x) := by
      have h : ContinuousAt (D k ∘ uncurry q) (p k x,x) := (hc k _ hx).comp (f := uncurry q) hq.continuousAt
      exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp
        (f := D k ∘ uncurry q) h
    have c₂ : ContinuousAt (uncurry g₂) (p k x,x) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      have h : ContinuousAt (D i ∘ uncurry q) (p k x,x) := (hc i _ hx).comp (f := uncurry q) hq.continuousAt
      exact h.smul continuousAt_const
    have h₃ := (hasStrictFDerivAt_uncurry_coprod (u := (p k x,x)) (f := fun s y => f (q s y))
      (f₁ := g₁) (f₂ := g₂) h₁ h₂ c₁ c₂).hasFDerivAt
    have h₄ : HasFDerivAt (fun y => (p k y,y)) ((p k).prod (.id ℝ _)) x :=
      (p k).hasFDerivAt.prodMk (hasFDerivAt_id x)
    have h₅ := HasFDerivAt.comp (f := fun y => (p k y,y)) x h₃ h₄
    simp_rw [he]
    refine h₅.congr_fderiv ?_
    ext y
    simp only [Finset.sum_insert hk]
    change (ContinuousLinearMap.toSpanSingleton ℝ (D k (q (p k x) x))) (p k y) +
      (∑ i ∈ J, D i (q (p k x) x) • p i) y = _
    simp [mul_comm]

theorem coordinate_derivative [Fintype I] (b : I → E) (p : I → E →L[ℝ] ℝ)
    (h : ∀ x, ∑ i, p i x • b i = x) (ho : IsOpen U)
    (hd : ∀ i, ∀ x ∈ U, HasDerivAt (fun t : ℝ => f (x + t • b i)) (D i x) 0)
    (hc : ∀ i, ∀ x ∈ U, ContinuousAt (D i) x) {x : E} (hx : x ∈ U) :
    HasFDerivAt f (∑ i, D i x • p i) x := by
  simpa only [h,zero_add] using partial_sum b p ho hd hc Finset.univ 0 x (by rwa [h,zero_add])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
end
