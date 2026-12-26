module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Mask
import Mathlib.Algebra.Order.Star.Real

/-! Retaining the perturbations only on the open columns in the square estimate of
the moving pieces. See positive/pinch.md (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V n : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] {K m N : ℕ}
  (F : Flow V K) (step : V × Fin m ≃ Fin K) (start : V → Fin m → ℕ) (γ θ : Fin K → ℝ)

variable {F step start γ θ} {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ} {l : ℝ}

/-- The first difference with one marked free slot. The multiplier is arbitrary so that this
also applies to the predictable replies, with multiplier one. -/
theorem restOne_masked (h : Observed F step start γ δ₁ δ₂ l N) (hw : ∀ k, (θ k * γ k)^2 ≤ l / m)
    (hθ : ∀ k, |θ k| ≤ 2) (e : n → ℕ) (c : n → ℝ) (p : n → V)
    (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1)
    (he : ∀ x u a, (step (x,u)).val < e a → start x u ≤ start (p a) u)
    (D : Fin K → V → ℝ) (hD : ∀ k : Fin K, ∀ a, k.val < e a → D k (p a) = δ₁ k (p a))
    (I : V → Prop) :
    norm 2 (keep (fun _ a => I (p a)) (restOne F step start γ θ e c p)) ≤
      √l * gapRest F γ (fun k => (step.symm k).1) start I + errOne F m D l N I := by
  exact answers_sub_live step start h.sweep h.short h.nonneg hw hθ F.τ e c p hc F.first D
    (fun k => Matrix.of (F.two k)) (fun k a hk => by rw [hD k a hk]; exact h.first k _) (fun u => F.frozenTwo fun x => start x u)
    (initialPhase F step start γ) (fun x u a ha hτ => by
      have h1 := he x u a ha
      have h2 := h.sweep.before x u
      have h3 : min (min (start x u) (start (p a) u)) F.τ = start x u := by omega
      simp only [Flow.frozenTwo, of_apply, h3]) I

/-- The second difference with the first free slot marked. -/
theorem restTwo_masked (h : Observed F step start γ δ₁ δ₂ l N) (hF : F.Symmetric)
    (hw : ∀ k, (θ k * γ k)^2 ≤ l / m) (hθ : ∀ k, |θ k| ≤ 2)
    (e : n → ℕ) (c : n → ℝ) (p : n → V × V) (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1)
    (he : ∀ x u a, (step (x,u)).val < e a → start x u ≤ start (p a).1 u ∧ start x u ≤ start (p a).2 u)
    (D : Fin K → V → V → ℝ)
    (hD : ∀ k : Fin K, ∀ a, k.val < e a → D k (p a).1 (p a).2 = δ₂ k (p a).1 (p a).2)
    (I : V → Prop) :
    norm 2 (keep (fun _ a => I (p a).1) (restTwo F step γ θ e c p)) ≤
      √l * gapThree F start I + errTwo F m D l N I := by
  have h1 := answers_sub_live step start h.sweep h.short h.nonneg hw hθ F.τ e c p hc
    (fun k y => F.second k y.1 y.2) (fun k y => D k y.1 y.2)
    (fun k => Matrix.of fun x y => F.three k x y.1 y.2) (fun k y hy => by rw [hD k y hy]; exact h.second k _ _)
    (fun u => F.frozenThree fun x => start x u) (fun _ => initThree F) (fun x u a ha hτ => by
      have h1 := he x u a ha
      have h2 := h.sweep.before x u
      have h3 : min (min (start x u) (min (start (p a).1 u) (start (p a).2 u))) F.τ =
          start x u := by omega
      simp only [Flow.frozenThree, of_apply, h3]) (fun y => I y.1)
  have h2 (u : Fin m) : norm 2 (keep (fun _ c => I c.1)
      (F.frozenThree (fun x => start x u) - initThree F)) =
      norm 2 (keep (fun x _ => I x) (F.frozenThree (fun x => start x u) - initThree F)) := by
    rw [← norm_two_swap]
    congr 1
    refine Matrix.ext fun x p => ?_
    simp only [keep, of_apply, Matrix.sub_apply, initThree]
    rw [frozenThree_swap hF _ p.1 x p.2, hF.swap]
  simp only [h2, Fintype.sum_prod_type, of_apply] at h1
  exact h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
