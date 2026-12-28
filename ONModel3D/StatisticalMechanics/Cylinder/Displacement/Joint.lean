module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Loss

/-! A joint orbit average for conditional comparisons after deleting one spin. -/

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

def factor (J : V → V → ℝ) (H : V → SpinSpace N) (v : SpinSpace N) (a : V → ℝ) :=
  mass J (along v H) a * 2^Fintype.card V /
    Real.exp (energy J a + ∑ i, along v H i * a i)

theorem factor_pos (J : V → V → ℝ) (H : V → SpinSpace N) (v : SpinSpace N) (a : V → ℝ) :
    0 < factor J H v a :=
  div_pos (mul_pos (mass_pos a) (by positivity)) (Real.exp_pos _)

theorem orbit_factor (J : V → V → ℝ) (H : V → SpinSpace N) (hv : ‖v‖ = 1)
    (σ : V → Spin N) : orbit J H v (fun _ => 1) σ =
      Real.exp (spinAction J H σ) * factor J H v (along v (vectors σ)) := by
  rw [orbit_eq J H hv, factor,spinAction,action_split hv (vectors σ),Real.exp_add]
  change mass J (along v H) (along v (vectors σ)) * _ = _
  have he := Real.exp_pos (energy J (along v (vectors σ)) +
    ∑ i, along v H i * along v (vectors σ) i)
  field_simp

def joint (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (F : (V → Spin N) → ℝ) (σ : V → Spin N) :=
  ∑ s, orbit J H E.q F (mirror E.p s σ)

theorem joint_eq (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (F : (V → Spin N) → ℝ) (σ : V → Spin N) :
    joint J H E F σ = orbit J H E.p (conditional J H E.q F) σ *
      factor J H E.q (along E.q (vectors σ)) := by
  rw [joint]
  unfold orbit
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_assoc,conditional_eq_orbit J H E.norm_q,
    orbit_factor J H E.norm_q, along_other E.norm_p E.inner_qp]
  exact (div_mul_cancel₀ _ (mul_pos (Real.exp_pos _)
    (factor_pos J H E.q (along E.q (vectors σ)))).ne').symm

theorem posterior_ratio (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (F G : (V → Spin N) → ℝ) (σ : V → Spin N) :
    posterior J H E F σ / posterior J H E G σ = joint J H E F σ / joint J H E G σ := by
  rw [posterior,posterior,conditional_eq_orbit J H E.norm_p,conditional_eq_orbit J H E.norm_p,
    div_div_div_cancel_right₀ (orbit_pos J H E.p σ).ne',joint_eq,joint_eq,
    mul_div_mul_right _ _ (factor_pos J H E.q (along E.q (vectors σ))).ne']

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
