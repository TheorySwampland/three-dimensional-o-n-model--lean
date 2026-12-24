module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A real function on a finite power of the real line whose coordinate
derivatives are `n` times continuously differentiable is `n+1` times
continuously differentiable. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function Filter
open scoped Topology

variable {V : Type*} [Fintype V] [DecidableEq V] {f : (V → ℝ) → ℝ} {D : V → (V → ℝ) → ℝ}

/-- Vary only the coordinates in `S`. -/
private theorem hasFDerivAt_piecewise
    (hd : ∀ i a, HasDerivAt (fun t => f (update a i t)) (D i a) (a i))
    (hD : ∀ i, Continuous (D i)) (S : Finset V) : ∀ a x : V → ℝ,
      HasFDerivAt (fun x => f (S.piecewise x a)) (∑ i ∈ S, D i (S.piecewise x a) •
        (ContinuousLinearMap.proj i : (V → ℝ) →L[ℝ] ℝ)) x := by
  induction S using Finset.induction_on with
  | empty =>
    intro a x
    simpa using hasFDerivAt_const (f a) x
  | @insert k S hk ih =>
    intro a x
    let p (s : ℝ) (y : V → ℝ) : V → ℝ := S.piecewise y (update a k s)
    have hp : Continuous fun q : ℝ × (V → ℝ) => p q.1 q.2 := by
      refine continuous_pi fun j => ?_
      by_cases hj : j ∈ S
      · simp only [p, hj, Finset.piecewise_eq_of_mem]
        exact (continuous_apply j).comp continuous_snd
      · simp only [p, hj, not_false_eq_true, Finset.piecewise_eq_of_notMem]
        exact (continuous_apply j).comp ((continuous_const (y := a)).update k continuous_fst)
    have he (y : V → ℝ) : (insert k S).piecewise y a = p (y k) y := by
      funext j
      by_cases hj : j = k
      · subst hj
        simp [p, hk]
      · by_cases h : j ∈ S <;> simp [p, h, hj]
    have hpk (s : ℝ) (y : V → ℝ) : p s y k = s := by simp [p, hk]
    have hu (s t : ℝ) (y : V → ℝ) : update (p s y) k t = p t y := by
      funext j
      by_cases hj : j = k
      · subst hj
        simp [p, hk]
      · by_cases h : j ∈ S <;> simp [p, h, hj]
    let f₁ (s : ℝ) (y : V → ℝ) : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ (D k (p s y))
    let f₂ (s : ℝ) (y : V → ℝ) : (V → ℝ) →L[ℝ] ℝ :=
      ∑ i ∈ S, D i (p s y) • (ContinuousLinearMap.proj i : (V → ℝ) →L[ℝ] ℝ)
    have h1 (v : ℝ × (V → ℝ)) : HasFDerivAt (fun s => f (p s v.2)) (f₁ v.1 v.2) v.1 := by
      have := hd k (p v.1 v.2)
      simp only [hu, hpk] at this
      exact this.hasFDerivAt
    have h2 (v : ℝ × (V → ℝ)) : HasFDerivAt (fun y => f (p v.1 y)) (f₂ v.1 v.2) v.2 :=
      ih (update a k v.1) v.2
    have c1 : Continuous (uncurry f₁) :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp ((hD k).comp hp)
    have c2 : Continuous (uncurry f₂) := continuous_finsetSum _ fun i _ =>
      ((hD i).comp hp).smul continuous_const
    have h3 := (hasStrictFDerivAt_uncurry_coprod (u := (x k, x)) (f := fun s y => f (p s y))
      (f₁ := f₁) (f₂ := f₂) (Eventually.of_forall h1) (Eventually.of_forall h2) c1.continuousAt
        c2.continuousAt).hasFDerivAt
    have h4 : HasFDerivAt (fun y : V → ℝ => (y k, y))
        ((ContinuousLinearMap.proj k : (V → ℝ) →L[ℝ] ℝ).prod (.id ℝ _)) x :=
      ((ContinuousLinearMap.proj k : (V → ℝ) →L[ℝ] ℝ).hasFDerivAt).prodMk (hasFDerivAt_id x)
    have h5 := HasFDerivAt.comp (f := fun y : V → ℝ => (y k, y)) x h3 h4
    have e1 : (fun y => f ((insert k S).piecewise y a)) =
        (uncurry fun s y => f (p s y)) ∘ fun y => (y k, y) := funext fun y => by
      simp only [he]
      rfl
    rw [e1]
    refine h5.congr_fderiv ?_
    ext v
    simp only [he, Finset.sum_insert hk]
    change (ContinuousLinearMap.toSpanSingleton ℝ (D k (p (x k) x))) (v k) +
      (∑ i ∈ S, D i (p (x k) x) • (ContinuousLinearMap.proj i : (V → ℝ) →L[ℝ] ℝ)) v = _
    simp [mul_comm]

/-- Continuous coordinate derivatives give the full derivative. -/
theorem hasFDerivAt_of_partial
    (hd : ∀ i a, HasDerivAt (fun t => f (update a i t)) (D i a) (a i))
    (hD : ∀ i, Continuous (D i)) (a : V → ℝ) :
      HasFDerivAt f (∑ i, D i a • (ContinuousLinearMap.proj i : (V → ℝ) →L[ℝ] ℝ)) a := by
  simpa using hasFDerivAt_piecewise hd hD Finset.univ a a

theorem contDiff_succ_of_partial {n : ℕ}
    (hd : ∀ i a, HasDerivAt (fun t => f (update a i t)) (D i a) (a i))
    (hD : ∀ i, ContDiff ℝ n (D i)) : ContDiff ℝ (n + 1) f :=
  contDiff_succ_iff_hasFDerivAt.mpr ⟨_, ContDiff.sum fun i _ => (hD i).smul contDiff_const,
    hasFDerivAt_of_partial hd fun i => (hD i).continuous⟩

/-- The coordinate derivative of a differentiable function. -/
theorem hasDerivAt_partial (hf : ContDiff ℝ 1 f) (i : V) (a : V → ℝ) :
    HasDerivAt (fun t => f (update a i t)) (fderiv ℝ f a (Pi.single i 1)) (a i) := by
  have h1 := (hf.differentiable one_ne_zero).differentiableAt (x := update a i (a i))
  have h2 : HasDerivAt (update a i) (Pi.single i 1) (a i) := by
    refine hasDerivAt_pi.mpr fun j => ?_
    by_cases hj : j = i
    · subst hj
      simpa using hasDerivAt_id' (a j)
    · simpa [hj] using hasDerivAt_const (a i) (a j)
  have h := h1.hasFDerivAt.comp_hasDerivAt (a i) h2
  rwa [update_eq_self] at h

theorem contDiff_partial {n : ℕ} (hf : ContDiff ℝ (n + 1) f) (i : V) :
    ContDiff ℝ n fun a => fderiv ℝ f a (Pi.single i 1) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
