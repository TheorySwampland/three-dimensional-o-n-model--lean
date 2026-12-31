module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Energy.Difference
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic

/-! Uniform strong wall comparison. The action difference is evaluated
at the constant spin in the direction of the wall before taking the
error. Neither the number of free signs nor the applied field enters
the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Energy

open Filter
open ExternalField (Profile unit)
open PhaseDiagram.Pressure (box_card)

variable {N : ℕ+} {β : ℝ} {n r : ℕ}

private theorem volume (hn : 1 ≤ n) (hr : r ≤ n^8) :
    ((box r).card : ℝ) ≤ 27 * (n:ℝ)^24 := by
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hy : (r:ℝ) ≤ (n:ℝ)^8 := by exact_mod_cast hr
  rw [box_card]
  push_cast
  refine (pow_le_pow_left₀ (by positivity) (show 2*(r:ℝ)+1 ≤ 3*(n:ℝ)^8 from ?_) 3).trans_eq
    (by ring)
  linarith only [hy,one_le_pow₀ (n := 8) hx]

private theorem budget {B : ℝ} (hB : 0 ≤ B) (hn : 1 ≤ n) (hk : 27*B ≤ (n:ℝ))
    (hr : r ≤ n^8) :
    ((box r).card : ℝ) * B * (1 / (n:ℝ)^40) ≤ ((n:ℝ)^2)⁻¹ := by
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hx
  rw [← mul_div_assoc,mul_one,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (27 * (n:ℝ)^24) * B * (n:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (volume hn hr) hB) (sq_nonneg _)
    _ = 27 * B * (n:ℝ)^26 := by ring
    _ ≤ (n:ℝ) * (n:ℝ)^26 := mul_le_mul_of_nonneg_right hk (by positivity)
    _ ≤ (n:ℝ)^40 := by rw [← pow_succ']; exact pow_le_pow_right₀ hx (by decide)

theorem estimate (hβ : 0 ≤ β) (j : Fin N) (h : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≤ r → r ≤ n^8 →
      ∀ (K : Type) [Fintype K] (a : Fin N) (w : Profile N) (J : K → ↥(box r) → ℝ),
        Data β j h r w J → ∃ c : ℝ, ∀ σ ∈ good j n r,
          |(action β a j n r w J σ - c) - base β j h n r σ| ≤ ((n:ℝ)^2)⁻¹ := by
  let B := (N.val + 1 : ℝ) * (6*β)
  have hB : 0 ≤ B := by unfold B; positivity
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (27 * B))]
    with n hn hk r _ hr K inst a w J hd
  let τ : Pattern N (box r) := fun _ => unit j
  refine ⟨linear j h w τ + Wire.extra a J τ,fun σ hg => ?_⟩
  rw [action_eq β a j h]
  have he : base β j h n r σ + (linear j h w σ + Wire.extra a J σ) -
      (linear j h w τ + Wire.extra a J τ) - base β j h n r σ =
      (linear j h w σ - linear j h w τ) + (Wire.extra a J σ - Wire.extra a J τ) := by ring
  rw [he]
  refine (abs_add_le ..).trans ((add_le_add (linear_le hd hg) (extra_le hd hg a)).trans ?_)
  refine le_trans (le_of_eq ?_) (budget hB hn hk hr)
  unfold B
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Energy
end
