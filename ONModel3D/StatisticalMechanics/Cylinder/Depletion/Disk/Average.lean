module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Disk.Rotation
public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Charge
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Integral
import Mathlib.Tactic.Ring

/-! Sum the signs of the longitudinal and one transverse coordinate.
Their partition functions have the same interaction. Only the longitudinal
one sees the field. All remaining components enter a common weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Disk

open MeasureTheory hiding average
open LeeYang
open FixedCenter.Large
open FixedCenter.Large.Sign (Blind flip flip_hidden flip_other abs_unit energy continuous_energy
  average average_mul continuous_average integral_mul_average switch spread)
open Cylinder.Sign (axis interaction mass)

variable {I : Type} {N : ℕ+} {a b : Fin N}

theorem abs_coord_flip (a b : Fin N) (ε : I → ℤˣ) (σ : I → Spin N) :
    |coord b (flip a ε σ)| = |coord b σ| := by
  funext i
  change |(flip a ε σ i).val b| = |(σ i).val b|
  by_cases h : b = a
  · subst b
    rw [flip_hidden, abs_mul, abs_unit, one_mul]
  rw [flip_other ε σ i h]

variable [Fintype I]

def weight (A : I → I → ℝ) (b : Fin N) (σ : I → Spin N) : ℝ :=
  Real.exp (∑ k ∈ (Finset.univ.erase 0).erase b, energy A (coord k σ))

theorem continuous_weight (A : I → I → ℝ) (b : Fin N) :
    Continuous (weight A b) :=
  (continuous_finsetSum _ fun k _ => (continuous_energy A).comp (continuous_coord k)).rexp

theorem weight_congr (A : I → I → ℝ) (b : Fin N) (σ τ : I → Spin N)
    (he : ∀ i k, k ≠ 0 → k ≠ b → (σ i).val k = (τ i).val k) :
    weight A b σ = weight A b τ := by
  refine congrArg Real.exp (Finset.sum_congr rfl fun k hk => ?_)
  obtain ⟨hkb,hk⟩ := Finset.mem_erase.mp hk
  exact congrArg (energy A) (funext fun i => he i k (Finset.mem_erase.mp hk).1 hkb)

variable [DecidableEq I]

private theorem average_energy (A : I → I → ℝ) (b : Fin N) (σ : I → Spin N) :
    average b (fun τ => Real.exp (energy A (coord b τ))) σ =
      Wick.partition A |coord b σ| := by
  have he (ε : I → ℤˣ) : coord b (flip b ε σ) = switch ε (coord b σ) :=
    funext fun i => flip_hidden ε σ i
  have ha : Wick.partition A |coord b σ| = Wick.partition A (coord b σ) :=
    Wick.average_abs _ _
  rw [ha, Wick.partition, FixedCenter.Large.Sign.average_eq]
  simp only [average, spread, he, one_mul]

variable [AddCommGroup I] {β h : ℝ} {p : Site →+ I}

private theorem average_both (hb : b ≠ 0) (β : ℝ) (p : Site →+ I) (h : ℝ)
    (σ : I → Spin N) :
    average b (average 0 (fun τ => Real.exp (Sign.action β p h τ))) σ =
      (mass (interaction β p) (fun _ => h) |axis σ| * weight (interaction β p) b σ) *
        Wick.partition (interaction β p) |coord b σ| := by
  let A := interaction β p
  let H (τ : I → Spin N) := mass A (fun _ => h) |axis τ| * weight A b τ
  have hH : Blind b H := by
    intro ε τ
    have he : |axis (flip b ε τ)| = |axis τ| := abs_coord_flip b 0 ε τ
    have hw : weight A b (flip b ε τ) = weight A b τ :=
      weight_congr A b _ _ fun i _ _ hk => flip_other ε τ i hk
    simp only [H, he, hw]
  have he : average 0 (fun τ : I → Spin N => Real.exp (Sign.action β p h τ)) =
      fun τ => H τ * Real.exp (energy A (coord b τ)) := by
    funext τ
    have hr : Sign.remainder β p τ =
        (∑ k ∈ (Finset.univ.erase 0).erase b, energy A (coord k τ)) + energy A (coord b τ) :=
      (Finset.sum_erase_add _ (fun k => energy A (coord k τ))
        (Finset.mem_erase.mpr ⟨hb,Finset.mem_univ b⟩)).symm
    dsimp only [H]
    rw [Sign.average_exp, hr, Real.exp_add, ← mul_assoc, Sign.mass_abs]
    rfl
  rw [he, average_mul hH, average_energy]

theorem integral_pair (hb : b ≠ 0) (β : ℝ) (p : Site →+ I) (h : ℝ)
    {G : (I → Spin N) → ℝ} (hG : Continuous G) (h₀ : Blind 0 G) (hb' : Blind b G) :
    (∫ σ, G σ ∂Ghost.law N β p h) =
      (∫ σ, weight (interaction β p) b σ *
        (Wick.partition (interaction β p) |coord b σ| * G σ *
          mass (interaction β p) (fun _ => h) |axis σ|) ∂prior I N) /
        LeeYang.partition (Sign.action (N := N) β p h) := by
  rw [Ghost.law, Sign.integral_action_eq, LeeYang.mean,
    ← integral_mul_average h₀ hG Sign.continuous_action.rexp,
    ← integral_mul_average hb' hG (continuous_average Sign.continuous_action.rexp)]
  refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun σ => ?_))
  simp only [average_both hb]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Disk
end
