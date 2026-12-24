module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ride
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Grid
public import Mathlib.Analysis.Calculus.FDeriv.Partial

/-! The derivative of a smooth function along a wave which rotates finitely many
spins is the sum of its derivatives under the rotations of single spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open Color (swirl swirlAt)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (Within sample)
open Decouple (HasRotation total)
open Mark (Axes)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {N : ℕ+} {E : Axes N} {H : SpinConfiguration N → ℝ} {V : Site → SpinConfiguration N → ℝ}

/-- A function of two real variables with continuous partial derivatives, on the diagonal. -/
theorem hasDerivAt_diagonal {f f₁ f₂ : ℝ → ℝ → ℝ} (h₁ : ∀ s t, HasDerivAt (fun r => f r t) (f₁ s t) s)
    (h₂ : ∀ s t, HasDerivAt (fun r => f s r) (f₂ s t) t) (c₁ : Continuous (Function.uncurry f₁))
    (c₂ : Continuous (Function.uncurry f₂)) (t : ℝ) :
    HasDerivAt (fun t => f t t) (f₁ t t + f₂ t t) t := by
  let L (r : ℝ) : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ r
  have cL : Continuous L := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
  have h := (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (t, t)) (f := f)
    (f₁ := fun s t => L (f₁ s t)) (f₂ := fun s t => L (f₂ s t))
    (Eventually.of_forall fun v => (h₁ v.1 v.2).hasFDerivAt)
    (Eventually.of_forall fun v => (h₂ v.1 v.2).hasFDerivAt)
    (cL.comp c₁).continuousAt (cL.comp c₂).continuousAt).hasFDerivAt
  have h3 : HasDerivAt (fun t : ℝ => (t, t)) ((1:ℝ), (1:ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_id t)
  refine (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, t)) t h h3).congr_deriv ?_
  change (L (f₁ t t)).coprod (L (f₂ t t)) (1, 1) = _
  simp [L]

/-- Rotate the spins of a finite set. -/
def turned (E : Axes N) (θ : Site → ℝ) (Λ : Finset Site) (t : ℝ) (σ : SpinConfiguration N) :
    SpinConfiguration N := fun x => if x ∈ Λ then swirl E (t * θ x) (σ x) else σ x

theorem continuous_turned (E : Axes N) (θ : Site → ℝ) (Λ : Finset Site) :
    Continuous fun p : ℝ × SpinConfiguration N => turned E θ Λ p.1 p.2 := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ Λ
  · have h : (fun p : ℝ × SpinConfiguration N => turned E θ Λ p.1 p.2 x) =
        fun p => swirl E (p.1 * θ x) (p.2 x) := funext fun p => ite_eq_left hx
    rw [h]
    exact (Walk.continuous_swirl E).comp (f := fun p : ℝ × SpinConfiguration N =>
      (p.1 * θ x, p.2 x)) (by fun_prop)
  · have h : (fun p : ℝ × SpinConfiguration N => turned E θ Λ p.1 p.2 x) =
        fun p => p.2 x := funext fun p => ite_eq_right hx
    rw [h]
    fun_prop

theorem turned_insert {θ : Site → ℝ} {Λ : Finset Site} {x : Site} (hx : x ∉ Λ) (s t : ℝ)
    (σ : SpinConfiguration N) : swirlAt E x (s * θ x) (turned E θ Λ t σ) =
      turned E θ Λ t (swirlAt E x (s * θ x) σ) := by
  funext y
  by_cases hy : y = x
  · subst hy
    rw [Walk.swirlAt_self]
    simp only [turned, hx, ite_false, Walk.swirlAt_self]
  · rw [Walk.swirlAt_of_ne hy]
    simp only [turned, Walk.swirlAt_of_ne hy]

theorem turned_insert_diag {θ : Site → ℝ} {Λ : Finset Site} {x : Site} (hx : x ∉ Λ) (t : ℝ)
    (σ : SpinConfiguration N) : turned E θ (insert x Λ) t σ =
      swirlAt E x (t * θ x) (turned E θ Λ t σ) := by
  funext y
  by_cases hy : y = x
  · subst hy
    rw [Walk.swirlAt_self]
    simp [turned, hx]
  · rw [Walk.swirlAt_of_ne hy]
    simp [turned, hy]

theorem hasDerivAt_turned (h : HasRotation E H V) (θ : Site → ℝ) (Λ : Finset Site) (t : ℝ)
    (σ : SpinConfiguration N) : HasDerivAt (fun t => H (turned E θ Λ t σ))
      (∑ x ∈ Λ, θ x * V x (turned E θ Λ t σ)) t := by
  induction Λ using Finset.induction_on generalizing t σ with
  | empty =>
    have h0 (t : ℝ) : turned E θ ∅ t σ = σ := funext fun x => by simp [turned]
    simp only [h0, Finset.sum_empty]
    exact hasDerivAt_const t (H σ)
  | insert x Λ hx ih =>
    have cs : Continuous fun p : ℝ × ℝ => swirlAt E x (p.1 * θ x) (turned E θ Λ p.2 σ) :=
      (Walk.continuous_swirlAt E x).comp (f := fun p : ℝ × ℝ => (p.1 * θ x, turned E θ Λ p.2 σ))
        ((continuous_fst.mul continuous_const).prodMk ((continuous_turned E θ Λ).comp
          (f := fun p : ℝ × ℝ => (p.2, σ)) (by fun_prop)))
    have h1 (s t : ℝ) : HasDerivAt (fun r => H (swirlAt E x (r * θ x) (turned E θ Λ t σ)))
        (θ x * V x (swirlAt E x (s * θ x) (turned E θ Λ t σ))) s := by
      have h2 := Walk.hasDerivAt_shift (h.deriv x (swirlAt E x (s * θ x) (turned E θ Λ t σ)))
      have h3 := h2.comp s ((hasDerivAt_id s).mul_const (θ x))
      refine h3.congr_deriv ?_
      ring
    have h2 (s t : ℝ) : HasDerivAt (fun r => H (swirlAt E x (s * θ x) (turned E θ Λ r σ)))
        (∑ y ∈ Λ, θ y * V y (swirlAt E x (s * θ x) (turned E θ Λ t σ))) t := by
      simp only [turned_insert hx]
      exact ih t _
    have h3 := hasDerivAt_diagonal (f := fun s t => H (swirlAt E x (s * θ x) (turned E θ Λ t σ)))
      h1 h2 (continuous_const.mul ((h.continuous_deriv x).comp cs))
      (continuous_finsetSum _ fun y _ => continuous_const.mul ((h.continuous_deriv y).comp cs)) t
    simp only [turned_insert_diag hx, Finset.sum_insert hx]
    exact h3

/-- The derivative along a macroscopic wave. -/
theorem hasDerivAt_wave (h : HasRotation E H V) {b : RealTest} {M R : ℕ} (hb : Within M b)
    (hR : 1 ≤ R) (σ : SpinConfiguration N) :
    HasDerivAt (fun t => H (wave E b R t σ)) (total M R b V σ) 0 := by
  have h1 := hasDerivAt_turned h (fun x => sample R b x / (R:ℝ) ^ (1/2 : ℝ)) (box (M * R)) 0 σ
  have h2 (t : ℝ) : turned E (fun x => sample R b x / (R:ℝ) ^ (1/2 : ℝ)) (box (M * R)) t σ =
      wave E b R t σ := by
    funext x
    by_cases hx : x ∈ box (M * R)
    · simp [turned, wave, hx]
    · simp [turned, wave, hx, Compact.sample_zero hb hR hx, Walk.swirl_zero]
  have h3 : wave E b R 0 σ = σ := by
    funext x
    simp [wave, Walk.swirl_zero]
  simp only [h2, h3] at h1
  refine h1.congr_deriv ?_
  rw [total, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
