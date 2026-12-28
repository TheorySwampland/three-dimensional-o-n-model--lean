module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Reset
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Boundary

/-! A conditional product bound in the finite Gibbs law. -/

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

def penalty (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N) (A B : Finset V) :=
  mean (spinAction J H) fun σ => loss J H E.q A B σ + loss J H E.p A B σ

theorem penalty_nonneg (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N) (A B : Finset V) :
    0 ≤ penalty J H E A B :=
  (mean_const (H := spinAction J H) continuous_spinAction 0).symm.trans_le
    (mean_mono continuous_spinAction continuous_const
      ((continuous_loss _ _ _ _ _).fun_add (continuous_loss _ _ _ _ _))
      fun _ => add_nonneg (loss_nonneg _ _ _ _ _ _) (loss_nonneg _ _ _ _ _ _))

theorem cost_point_le (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (A B : Finset V) (hF : Continuous F)
    (h : ∀ σ, F σ ≤ C * (loss J H E.q A B σ + loss J H E.p A B σ)) :
    mean (spinAction J H) F ≤ C * penalty J H E A B := by
  rw [penalty,← mean_const_mul]
  exact mean_mono continuous_spinAction hF
    (continuous_const.fun_mul ((continuous_loss _ _ _ _ _).fun_add
      (continuous_loss _ _ _ _ _))) h

theorem pair_le (hJ : ∀ i j, 0 ≤ J i j) (H : V → SpinSpace N) (E : Axes N)
    (hF : Continuous F) (hG : Continuous G)
    (ha : DependsOn F (A : Set V)) (hc : ∀ σ, |F σ| ≤ C)
    (hb : DependsOn G (B : Set V)) (hd : ∀ σ, |G σ| ≤ D) :
    mean (spinAction J H) (fun σ => F σ * G σ) ≤
      mean (spinAction J H) (fun σ => F σ * posterior J H E G σ) + C*D*penalty J H E A B := by
  have h₁ := continuous_posterior (J := J) (H := H) E hF
  have h₂ := continuous_posterior (J := J) (H := H) E hG
  have h₃ := continuous_posterior (J := J) (H := H) E (hF.fun_mul hG)
  have he := cost_point_le J H E A B (h₃.fun_sub (h₁.fun_mul h₂)) (C := C*D)
    (fun σ => (le_abs_self _).trans (posterior_cov hJ H E ha hc hb hd σ))
  obtain ⟨hg,hg'⟩ := blind_posterior J H E G
  rw [mean_sub _ h₃ (h₁.fun_mul h₂) continuous_spinAction,
    mean_posterior _ _ _ (hF.fun_mul hG)] at he
  have ht := mean_posterior_mul J H E hg hg' h₂ hF
  simp only [mul_comm (posterior J H E G _)] at ht
  rw [ht] at he
  exact sub_le_iff_le_add'.mp he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
