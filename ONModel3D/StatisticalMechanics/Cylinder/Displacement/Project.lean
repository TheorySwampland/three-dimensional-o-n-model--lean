module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Tower

/-! Elementary identities for projection onto the two sets of signs. -/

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

theorem conditional_const (J : V → V → ℝ) (H : V → SpinSpace N) (v : SpinSpace N)
    (c : ℝ) (σ : V → Spin N) :
    conditional J H v (fun _ => c) σ = c := sign_const _ _ _ _

theorem conditional_mono (J : V → V → ℝ) (H : V → SpinSpace N) (v : SpinSpace N)
    (h : ∀ σ, F σ ≤ G σ) (σ : V → Spin N) :
    conditional J H v F σ ≤ conditional J H v G σ := sign_mono _ (fun _ => h _)

theorem conditional_abs (J : V → V → ℝ) (H : V → SpinSpace N) (v : SpinSpace N)
    (h : ∀ σ, |F σ| ≤ C) (σ : V → Spin N) :
    |conditional J H v F σ| ≤ C := abs_sign_le _ _ _ (fun _ => h _)

theorem posterior_const (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (c : ℝ) (σ : V → Spin N) : posterior J H E (fun _ => c) σ = c := by
  simp only [posterior, funext (conditional_const _ _ _ c),conditional_const]

theorem posterior_mono (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (h : ∀ σ, F σ ≤ G σ) (σ : V → Spin N) :
    posterior J H E F σ ≤ posterior J H E G σ :=
  conditional_mono _ _ _ (conditional_mono _ _ _ h) σ

theorem conditional_mul (J : V → V → ℝ) (H : V → SpinSpace N) (v : SpinSpace N)
    (hF : blind v F) (G : (V → Spin N) → ℝ) (σ : V → Spin N) :
    conditional J H v (fun η => F η * G η) σ = F σ * conditional J H v G σ := by
  unfold blind at hF
  simp only [conditional,hF,sign_linear]

theorem posterior_mul (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (h₁ : blind E.p F) (h₂ : blind E.q F) (G : (V → Spin N) → ℝ) :
    posterior J H E (fun η => F η * G η) = fun σ => F σ * posterior J H E G σ := by
  unfold posterior
  rw [funext (conditional_mul J H E.q h₂ G)]
  exact funext (conditional_mul J H E.p h₁ _)

theorem mean_posterior (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (hF : Continuous F) :
    mean (spinAction J H) (posterior J H E F) = mean (spinAction J H) F := by
  rw [posterior,mean_conditional _ _ E.norm_p (continuous_conditional E.q hF),
    mean_conditional _ _ E.norm_q hF]

theorem mean_posterior_mul (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (h₁ : blind E.p F) (h₂ : blind E.q F) (hF : Continuous F) (hG : Continuous G) :
    mean (spinAction J H) (fun σ => F σ * posterior J H E G σ) =
      mean (spinAction J H) (fun σ => F σ * G σ) := by
  rw [← posterior_mul J H E h₁ h₂]
  exact mean_posterior _ _ E (hF.mul hG)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
