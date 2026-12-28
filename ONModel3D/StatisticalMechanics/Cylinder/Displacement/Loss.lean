module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Project

/-! Control of conditional covariances by the two single-axis sign covariances. -/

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

def loss (J : V → V → ℝ) (H : V → SpinSpace N) (v : SpinSpace N)
    (A B : Finset V) (σ : V → Spin N) :=
  ∑ i ∈ A, ∑ j ∈ B, covariance J (along v H) (fun x => |along v (vectors σ) x|) i j

theorem continuous_covariance (J : V → V → ℝ) (ℓ : V → ℝ) (i j : V) :
    Continuous fun a => covariance J ℓ a i j :=
  by
    have hs (P : (V → ℤˣ) → ℝ) : Continuous (signMean J ℓ P) :=
      (contDiff_signSum (n := 0) P).continuous.div₀ continuous_mass
        (fun a => (mass_pos a).ne')
    unfold covariance
    exact ((hs _).sub ((hs _).mul (hs _))).abs

theorem continuous_loss (J : V → V → ℝ) (H : V → SpinSpace N) (v : SpinSpace N)
    (A B : Finset V) : Continuous (loss J H v A B) := by
  have ha : Continuous fun σ : V → Spin N => fun x => |along v (vectors σ) x| :=
    continuous_pi fun x => ((continuous_apply x).comp
      ((continuous_along v).comp continuous_vectors)).abs
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_covariance J (along v H) i j).comp ha

theorem loss_nonneg (J : V → V → ℝ) (H : V → SpinSpace N) (v : SpinSpace N)
    (A B : Finset V) (σ : V → Spin N) : 0 ≤ loss J H v A B σ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem conditional_cov (hJ : ∀ i j, 0 ≤ J i j) (H : V → SpinSpace N) (v : SpinSpace N)
    (ha : reads v A F) (hc : ∀ σ, |F σ| ≤ C) (hb : reads v B G) (hd : ∀ σ, |G σ| ≤ D)
    (σ : V → Spin N) :
    |conditional J H v (fun τ => F τ * G τ) σ - conditional J H v F σ * conditional J H v G σ| ≤
      C*D * loss J H v A B σ :=
  sign_cov hJ _ _ (ha σ) (fun _ => hc _) (hb σ) (fun _ => hd _)

theorem posterior_cov (hJ : ∀ i j, 0 ≤ J i j) (H : V → SpinSpace N) (E : Axes N)
    (ha : DependsOn F (A : Set V)) (hc : ∀ σ, |F σ| ≤ C)
    (hb : DependsOn G (B : Set V)) (hd : ∀ σ, |G σ| ≤ D) (σ : V → Spin N) :
    |posterior J H E (fun τ => F τ * G τ) σ - posterior J H E F σ * posterior J H E G σ| ≤
      C*D * (loss J H E.q A B σ + loss J H E.p A B σ) := by
  let R := conditional J H E.q
  have hu := conditional_cov hJ H E.p
    (reads_conditional J H E.norm_p E.norm_q E.orthogonal (reads_of_dependsOn _ ha))
    (conditional_abs J H E.q hc)
    (reads_conditional J H E.norm_p E.norm_q E.orthogonal (reads_of_dependsOn _ hb))
    (conditional_abs J H E.q hd) σ
  rw [mul_add]
  refine (abs_sub_le _ (conditional J H E.p (fun τ => R F τ * R G τ) σ) _).trans
    (add_le_add ?_ hu)
  unfold posterior
  change |conditional J H E.p (R (fun τ => F τ * G τ)) σ -
    conditional J H E.p (fun τ => R F τ * R G τ) σ| ≤ _
  unfold conditional
  rw [← sign_sub]
  apply abs_sign_le
  intro s
  have he := conditional_cov hJ H E.q (reads_of_dependsOn _ ha) hc
    (reads_of_dependsOn _ hb) hd (mirror E.p s σ)
  simp only [loss,along_other E.norm_p E.inner_qp] at he
  exact he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
