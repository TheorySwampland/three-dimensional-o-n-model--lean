module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Penalty

/-! A local sign-insensitive observable with zero conditional average has small correlation with a remote function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open MeasureTheory Filter
open Stiffness
open Stiffness.Mark
open FixedCenter.Large.Wick (signed energy)
open LeeYang (mean prior partition)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
variable {J : V → V → ℝ} {H : V → SpinSpace N} {f ℓ q a : V → ℝ}
variable {u v : SpinSpace N} {E : Axes N}
variable {F G : (V → Spin N) → ℝ} {A B : Finset V} {C D : ℝ}

open LayerBridge.Capacity (mean_add mean_sub mean_const_mul mean_mono mean_const
  mean_le abs_mean_le)

def orthogonal (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (i : V) (G : (V → Spin N) → ℝ) : Prop :=
  ∀ g : (V → Spin N) → ℝ, Continuous g → blind E.p g → blind E.q g →
    (∀ σ τ, (∀ j, j ≠ i → σ j = τ j) → g σ = g τ) →
      mean (spinAction J H) (fun σ => G σ * g σ) = 0

theorem mean_remote (h : Control J H D) (i : V) {R : ℝ}
    (hF : Continuous F) (hG : Continuous G) (h₁ : blind E.p G) (h₂ : blind E.q G)
    (hg : orthogonal J H E i G) (ha : DependsOn F (A : Set V)) (hi : i ∉ A)
    (hc : ∀ σ, |F σ| ≤ C) (hr : ∀ σ, |G σ| ≤ R) :
    mean (spinAction J H) (fun σ => G σ * F σ) ≤
      (R*(C*Real.exp D/Real.exp (-D))) * penalty J H E A (starSet J i) := by
  have hP := continuous_posterior (J := J) (H := H) E hF
  have hR := continuous_reset h E i hF
  obtain ⟨hu,hv⟩ := reset_blind J H E i F
  have hz := hg _ hR hu hv (fun _ _ he => reset_off h.symm H E i ha hi he)
  rw [← mean_posterior_mul J H E h₁ h₂ hG hF, ← sub_zero (mean _ _), ← hz,
    ← mean_sub _ (hG.fun_mul hP) (hG.fun_mul hR) continuous_spinAction]
  refine cost_point_le _ _ _ _ _ ((hG.fun_mul hP).fun_sub (hG.fun_mul hR)) ?_
  intro σ
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul (hr σ) (abs_reset h E i ha hc σ) (abs_nonneg _)
    ((abs_nonneg _).trans (hr σ))).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
