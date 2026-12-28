module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Order
public import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Tactic

/-! Positive association on the oriented sign cube and its covariance consequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open FixedCenter.Large.Sign (flip unit)
open Sign (axis action interaction)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h : ℝ} {p : Site →+ T} {c : Fin N}


variable {σ : T → Spin N} {X Y : (T → ℤˣ) → ℝ}

omit [AddCommGroup T] in
theorem mean_encoded (H : (T → Spin N) → ℝ) (σ : T → Spin N) (X : (T → ℤˣ) → ℝ) :
    mean H σ X = (∑ b : T → Bool, Real.exp (H (flip 0 (encode σ b) σ)) * X (encode σ b)) /
      ∑ b : T → Bool, Real.exp (H (flip 0 (encode σ b) σ)) := by
  rw [mean]
  exact congrArg₂ (· / ·)
    (Fintype.sum_equiv (encode σ) (fun b => Real.exp (H (flip 0 (encode σ b) σ)) * X (encode σ b))
      (fun ε => X ε * Real.exp (H (flip 0 ε σ))) fun _ => mul_comm _ _).symm
    (Fintype.sum_equiv (encode σ) (fun b => Real.exp (H (flip 0 (encode σ b) σ)))
      (fun ε => Real.exp (H (flip 0 ε σ))) fun _ => rfl).symm

theorem cov_nonneg_of_nonneg (hβ : 0 ≤ β) (p : Site →+ T) (h : ℝ)
    (hX : Monotone fun b => X (encode σ b)) (hY : Monotone fun b => Y (encode σ b))
    (hx : ∀ b, 0 ≤ X (encode σ b)) (hy : ∀ b, 0 ≤ Y (encode σ b)) :
    0 ≤ cov (action β p h) σ X Y := by
  let W b := Real.exp (action β p h (flip 0 (encode σ b) σ))
  have hw (b) : 0 < W b := Real.exp_pos _
  have hZ : 0 < ∑ b, W b := sum_pos (fun b _ => hw b) univ_nonempty
  have hmod (b d) : W b * W d ≤ W (b ⊓ d) * W (b ⊔ d) := by
    simp only [W, ← Real.exp_add, Real.exp_le_exp]
    exact action_order hβ p h σ b d
  have hcov := fkg (μ := W) (f := fun b => X (encode σ b)) (g := fun b => Y (encode σ b))
    (fun b => (hw b).le) hx hy hX hY hmod
  rw [cov, sub_nonneg, mean_encoded, mean_encoded, mean_encoded,
    div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  exact (mul_le_mul_of_nonneg_right hcov hZ.le).trans_eq (by dsimp only [W]; ring)

theorem cov_nonneg (hβ : 0 ≤ β) (p : Site →+ T) (h : ℝ)
    (hX : Monotone fun b => X (encode σ b)) (hY : Monotone fun b => Y (encode σ b)) :
    0 ≤ cov (action β p h) σ X Y := by
  have h := cov_nonneg_of_nonneg (σ := σ) (X := fun ε => X ε - X (encode σ ⊥))
    (Y := fun ε => Y ε - Y (encode σ ⊥)) hβ p h
    (fun _ _ hab => sub_le_sub_right (hX hab) _)
    (fun _ _ hab => sub_le_sub_right (hY hab) _)
    (fun _ => sub_nonneg.mpr (hX bot_le)) (fun _ => sub_nonneg.mpr (hY bot_le))
  rw [cov_sub, cov_const, sub_zero, cov_comm, cov_sub, cov_const, sub_zero, cov_comm] at h
  exact h

theorem cov_dominate (hβ : 0 ≤ β) (p : Site →+ T) (h : ℝ)
    {U V : (T → ℤˣ) → ℝ}
    (hX : Monotone fun b => U (encode σ b) + X (encode σ b))
    (hX' : Monotone fun b => U (encode σ b) - X (encode σ b))
    (hY : Monotone fun b => V (encode σ b) + Y (encode σ b))
    (hY' : Monotone fun b => V (encode σ b) - Y (encode σ b)) :
    |cov (action β p h) σ X Y| ≤ cov (action β p h) σ U V := by
  have hpp := cov_nonneg (σ := σ) (X := fun ε => U ε + X ε) (Y := fun ε => V ε + Y ε) hβ p h hX hY
  have hpn := cov_nonneg (σ := σ) (X := fun ε => U ε + X ε) (Y := fun ε => V ε - Y ε) hβ p h hX hY'
  have hnp := cov_nonneg (σ := σ) (X := fun ε => U ε - X ε) (Y := fun ε => V ε + Y ε) hβ p h hX' hY
  have hnn := cov_nonneg (σ := σ) (X := fun ε => U ε - X ε) (Y := fun ε => V ε - Y ε) hβ p h hX' hY'
  rw [cov_add, cov_comm _ _ U, cov_comm _ _ X, cov_add, cov_add] at hpp
  rw [cov_add, cov_comm _ _ U, cov_comm _ _ X, cov_sub, cov_sub] at hpn
  rw [cov_sub, cov_comm _ _ U, cov_comm _ _ X, cov_add, cov_add] at hnp
  rw [cov_sub, cov_comm _ _ U, cov_comm _ _ X, cov_sub, cov_sub] at hnn
  rw [cov_comm _ _ X, cov_comm _ _ U, abs_le]
  constructor <;> linarith only [hpp,hpn,hnp,hnn]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
