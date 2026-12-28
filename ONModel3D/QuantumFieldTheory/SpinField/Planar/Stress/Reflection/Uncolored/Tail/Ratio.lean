module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Tail.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Partition
import Mathlib.Tactic.Ring

/-!
# Monotonicity of terminal sign loss

A terminal sign is absorbed into the coupling of its incident edges.
After this change all sign assignments use the same monomials. The
aligned partition dominates each signed partition in the ratio order.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Tail

open Critical.AxialComparison
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval

variable {V E : Type} [DecidableEq V] (x y : E → V) (K : E → ℝ) (M : Finset V)

def freePower (i : V) : V → ℕ := if i ∈ M then Pi.single i 1 else 0

def term (e : E) : V → ℕ := freePower M (x e) + freePower M (y e)

def fixedSign (τ : V → Bool) (i : V) : ℝ := if i ∈ M then 1 else sign (τ i)

def factor (τ : V → Bool) (e : E) : ℝ := fixedSign M τ (x e) * fixedSign M τ (y e)

def signedBond (τ : V → Bool) : Coupling V E :=
  fun u e => bondStrength x y K u e * factor x y M τ e

theorem abs_fixedSign (τ : V → Bool) (i : V) : |fixedSign M τ i| = 1 := by
  by_cases hi : i ∈ M
  · simp [fixedSign, hi]
  · cases h : τ i <;> simp [fixedSign, hi, h, sign]

theorem abs_factor (τ : V → Bool) (e : E) : |factor x y M τ e| = 1 := by
  rw [factor, abs_mul, abs_fixedSign, abs_fixedSign, one_mul]

theorem signedBond_aligned : signedBond x y K M (fun _ => true) = bondStrength x y K := by
  funext u e
  simp [signedBond, factor, fixedSign, sign]

theorem signedBond_dominated {K : E → ℝ} (hK : 0 ≤ K) (τ : V → Bool) :
    Dominated (bondStrength x y K) (signedBond x y K M τ) := by
  refine ⟨continuous_pi fun e => ((continuous_apply e).comp (continuous_bondStrength x y K)).mul_const _,
    fun u e => ?_, fun u v h e => ?_⟩
  · rw [signedBond, abs_mul, abs_factor, mul_one, abs_of_nonneg (bondStrength_nonneg x y hK u e)]
  · rw [signedBond, signedBond, ← sub_mul, abs_mul, abs_factor, mul_one,
      abs_of_nonneg (sub_nonneg.mpr (monotone_bondStrength x y hK h e))]

variable [Fintype V]

theorem fixedSign_mul (τ c : V → Bool) (i : V) :
    fixedSign M τ i * monomial (freePower M i) c = sign (signPut M τ c i) := by
  by_cases hi : i ∈ M
  · simp [fixedSign, freePower, signPut, hi, sign_single]
  · simp [fixedSign, freePower, signPut, hi]

variable [Fintype E]

theorem pinZ_eq (u : V → I) (τ : V → Bool) :
    pinZ x y K M u τ = Uncolored.partition (term x y M) (signedBond x y K M τ) u := by
  simp only [pinZ, Uncolored.partition, numerator, monomial_zero, mul_one, signWeight, boltzmann]
  refine Finset.sum_congr rfl fun c _ => congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  simp only [signedCoordinate, signedBond, term, factor, monomial_add, ← fixedSign_mul,
    bondStrength]
  ring

theorem pinZ_pos (u : V → I) (τ : V → Bool) : 0 < pinZ x y K M u τ := by
  rw [pinZ_eq]
  exact partition_positive _ _ _

theorem continuous_pinZ (τ : V → Bool) : Continuous (fun u => pinZ x y K M u τ) := by
  simp only [pinZ_eq]
  exact continuous_partition _ (continuous_pi fun e =>
    ((continuous_apply e).comp (continuous_bondStrength x y K)).mul_const _)

theorem pinZ_neg (u : V → I) (τ : V → Bool) :
    pinZ x y K M u (fun i => !(τ i)) = pinZ x y K M u τ := by
  let f : (V → Bool) → (V → Bool) := fun b i => !(b i)
  have hf : Function.Involutive f := fun b => funext fun i => Bool.not_not _
  unfold pinZ
  refine Fintype.sum_equiv hf.toPerm _ _ fun c => ?_
  have he (i : V) : signedCoordinate u (signPut M (fun j => !(τ j)) c) i =
      -signedCoordinate u (signPut M τ (f c)) i := by
    by_cases hi : i ∈ M
    · cases h : c i <;> simp [signedCoordinate, signPut, hi, sign, f, h]
    · cases h : τ i <;> simp [signedCoordinate, signPut, hi, sign, h]
  change signWeight x y K u (signPut M (fun j => !(τ j)) c) =
    signWeight x y K u (signPut M τ (f c))
  simp only [signWeight, he, neg_mul_neg]

theorem pinZ_aligned (u : V → I) :
    pinZ x y K M u (fun _ => false) = Uncolored.partition (term x y M) (bondStrength x y K) u := by
  have he := pinZ_neg x y K M u (fun _ => true)
  simp only [Bool.not_true] at he
  rw [he, pinZ_eq, signedBond_aligned]

theorem continuous_loss (T : Finset V) : Continuous (loss x y K M T) :=
  continuous_const.sub ((continuous_pinZ x y K M _).div (continuous_pinZ x y K M _)
    fun u => (pinZ_pos _ _ _ _ u _).ne')

theorem monotone_loss {K : E → ℝ} (hK : 0 ≤ K) (T : Finset V) :
    Monotone (loss x y K M T) := by
  intro u v h
  unfold loss
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (pinZ_pos _ _ _ _ _ _) (pinZ_pos _ _ _ _ _ _),
    pinZ_aligned, pinZ_aligned, pinZ_eq, pinZ_eq]
  exact (signedBond_dominated x y M hK _).relative _ u v h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Tail
end
