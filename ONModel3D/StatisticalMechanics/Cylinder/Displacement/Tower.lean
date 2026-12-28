module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Orbit

/-! The finite orbit average is the Gibbs conditional expectation for one sign coordinate. -/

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

def orbit (J : V → V → ℝ) (H : V → SpinSpace N) (v : SpinSpace N)
    (F : (V → Spin N) → ℝ) (σ : V → Spin N) :=
  ∑ s, F (mirror v s σ) * Real.exp (spinAction J H (mirror v s σ))

theorem orbit_pos (J : V → V → ℝ) (H : V → SpinSpace N) (v : SpinSpace N)
    (σ : V → Spin N) : 0 < orbit J H v (fun _ => 1) σ :=
  Finset.sum_pos (fun _ _ => mul_pos one_pos (Real.exp_pos _)) Finset.univ_nonempty

theorem orbit_eq (J : V → V → ℝ) (H : V → SpinSpace N) (hv : ‖v‖ = 1)
    (F : (V → Spin N) → ℝ) (σ : V → Spin N) :
    orbit J H v F σ =
      signSum J (along v H) (fun s => F (mirror v s σ)) (along v (vectors σ)) *
      (2^Fintype.card V * Real.exp (action J H (drop v (vectors σ)))) := by
  simp only [orbit, spinAction, action_split hv (vectors (mirror v _ _)),
    along_mirror hv,drop_mirror hv,signSum]
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity), Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by rw [Real.exp_add,mul_assoc]

theorem conditional_eq_orbit (J : V → V → ℝ) (H : V → SpinSpace N) (hv : ‖v‖ = 1)
    (F : (V → Spin N) → ℝ) (σ : V → Spin N) :
    conditional J H v F σ = orbit J H v F σ / orbit J H v (fun _ => 1) σ := by
  rw [orbit_eq J H hv, orbit_eq J H hv, mul_div_mul_right _ _ (by positivity)]
  rfl

theorem integral_orbit (J : V → V → ℝ) (H : V → SpinSpace N) (v : SpinSpace N)
    (hF : Continuous F) :
    (∫ σ, orbit J H v F σ ∂prior V N) =
      Fintype.card (V → ℤˣ) * ∫ σ, F σ * Real.exp (spinAction J H σ) ∂prior V N := by
  have hc : Continuous fun σ => F σ * Real.exp (spinAction J H σ) :=
    hF.mul continuous_spinAction.rexp
  simp only [orbit]
  have hi (s) : Integrable (fun σ => F (mirror v s σ) * Real.exp (spinAction J H (mirror v s σ)))
      (prior V N) := integrable_prior (hc.comp (Axes.continuous_mirror v s))
  rw [integral_finsetSum _ fun s _ => hi s]
  simp_rw [integral_mirror v _ (fun σ => F σ * Real.exp (spinAction J H σ))]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem mean_conditional (J : V → V → ℝ) (H : V → SpinSpace N)
    (hv : ‖v‖ = 1) (hF : Continuous F) :
    mean (spinAction J H) (conditional J H v F) = mean (spinAction J H) F := by
  have he : orbit J H v (conditional J H v F) = orbit J H v F := by
    funext σ
    have hb : ∀ s τ, conditional J H v F (mirror v s τ) = conditional J H v F τ :=
      blind_conditional _ _ hv _
    calc
      _ = conditional J H v F σ * orbit J H v (fun _ => 1) σ := by
        simp only [orbit, hb, one_mul, Finset.mul_sum]
      _ = _ := by
        rw [conditional_eq_orbit J H hv,div_mul_cancel₀ _ (orbit_pos J H v σ).ne']
  have hp : (Fintype.card (V → ℤˣ) : ℝ) ≠ 0 := by positivity
  unfold mean
  congr 1
  apply mul_left_cancel₀ hp
  rw [← integral_orbit J H v (continuous_conditional v hF), he, integral_orbit J H v hF]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
