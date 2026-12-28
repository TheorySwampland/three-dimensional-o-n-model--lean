module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Delete

/-! Removing one site from a sign projection and bounding the error by local posterior correlations. -/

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

def reset (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (i : V) (F : (V → Spin N) → ℝ) (σ : V → Spin N) :=
  posterior J H E (fun η => F η * remove J H i η) σ / posterior J H E (remove J H i) σ

theorem posterior_remove (h : Control J H D) (E : Axes N) (i : V) (σ : V → Spin N) :
    Real.exp (-D) ≤ posterior J H E (remove J H i) σ :=
  (posterior_const J H E _ σ).symm.trans_le
    (posterior_mono J H E (fun τ => (remove_bounds h i τ).1) σ)

theorem continuous_reset (h : Control J H D) (E : Axes N) (i : V) (hF : Continuous F) :
    Continuous (reset J H E i F) :=
  (continuous_posterior E (hF.fun_mul (continuous_remove _ _ i))).div₀
    (continuous_posterior E (continuous_remove _ _ _))
    (fun σ => ((Real.exp_pos _).trans_le (posterior_remove h E i σ)).ne')

theorem reset_blind (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (i : V) (F : (V → Spin N) → ℝ) :
    blind E.p (reset J H E i F) ∧ blind E.q (reset J H E i F) := by
  constructor <;> intro s σ <;> unfold reset
  · rw [(blind_posterior _ _ _ _).1 s σ, (blind_posterior _ _ _ _).1 s σ]
  · rw [(blind_posterior _ _ _ _).2 s σ, (blind_posterior _ _ _ _).2 s σ]

theorem reset_off (hs : ∀ i j, J i j = J j i) (H : V → SpinSpace N) (E : Axes N)
    (i : V) (hF : DependsOn F (A : Set V)) (hi : i ∉ A)
    {σ τ : V → Spin N} (he : ∀ j, j ≠ i → σ j = τ j) :
    reset J H E i F σ = reset J H E i F τ := by
  have ht := joint_off hs H E i (F := fun _ => 1) (fun _ _ _ => rfl) he
  simp only [one_mul] at ht
  have hg (σ τ : V → Spin N) (h : ∀ j, j ≠ i → σ j = τ j) : F σ = F τ :=
    hF fun j hj => h j (fun e => hi (e ▸ hj))
  rw [reset,reset,posterior_ratio,posterior_ratio,joint_off hs H E i hg he,ht]

theorem abs_reset (h : Control J H D) (E : Axes N)
    (i : V) (hF : DependsOn F (A : Set V)) (hc : ∀ σ, |F σ| ≤ C)
    (σ : V → Spin N) :
    |posterior J H E F σ - reset J H E i F σ| ≤
      (C*Real.exp D * (loss J H E.q A (starSet J i) σ + loss J H E.p A (starSet J i) σ)) /
        Real.exp (-D) := by
  have hp := posterior_remove h E i σ
  have ht := (Real.exp_pos _).trans_le hp
  rw [abs_sub_comm, reset, div_sub' ht.ne',abs_div,abs_of_pos ht,
    mul_comm (posterior J H E (remove J H i) σ)]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (Real.exp_pos _) hp).trans ?_
  exact div_le_div_of_nonneg_right (posterior_cov h.nonneg H E hF hc (remove_reads J H i)
    (fun τ => (remove_bounds h i τ).2) σ) (Real.exp_pos _).le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
