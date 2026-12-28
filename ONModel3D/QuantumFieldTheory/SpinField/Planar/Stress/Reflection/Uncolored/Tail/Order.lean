module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Tail.Ratio
import Mathlib.Tactic.Ring

/-!
# Moving the terminal amplitudes to their extreme values

The amplitude variables on the unrevealed vertices remain free.
Freezing the others amounts to multiplying each bond by a fixed
factor. This preserves the comparison of increments needed for the
partition ratios.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Tail

open Critical.AxialComparison
open scoped unitInterval

variable {V E : Type} [DecidableEq V] (M : Finset V)

theorem continuous_put (b : V → I) : Continuous (put M b) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ M
  · simp only [put, ite_eq_left hi]
    exact continuous_apply i
  · simp only [put, ite_eq_right hi]
    exact continuous_const

theorem put_mono {b c u v : V → I} (h : b ≤ c) (e : u ≤ v) : put M b u ≤ put M c v := by
  intro i
  by_cases hi : i ∈ M
  · simpa only [put, ite_eq_left hi] using e i
  · simpa only [put, ite_eq_right hi] using h i

theorem put_inf (b u v : V → I) : put M b (u ⊓ v) = put M b u ⊓ put M b v := by
  funext i
  by_cases hi : i ∈ M <;> simp [put, hi]

theorem put_sup (b u v : V → I) : put M b (u ⊔ v) = put M b u ⊔ put M b v := by
  funext i
  by_cases hi : i ∈ M <;> simp [put, hi]

theorem put_other (b u : V → I) : put M (otherBlock b) (otherBlock u) =
    otherBlock (put M b u) := by
  funext i
  by_cases hi : i ∈ M <;> simp [put, hi, otherBlock]

theorem put_one (b u : V → I) : put M b u ≤ put M 1 u :=
  put_mono M (fun i => (b i).property.2) le_rfl

theorem radius_put (b u : V → I) (i : V) :
    radius (put M b u) i = radius (put M b 1) i * radius (put M 1 u) i := by
  by_cases hi : i ∈ M <;> simp [radius, put, hi]

variable (x y : E → V) {J K : E → ℝ} {b c : V → I}

def strengths (K : E → ℝ) (b : V → I) : Coupling V E :=
  fun u => bondStrength x y K (put M b u)

theorem strengths_ferromagnetic (hk : 0 ≤ K) (b : V → I) :
    Ferromagnetic (strengths M x y K b) := by
  refine ⟨⟨(continuous_bondStrength x y K).comp (continuous_put M b),
    fun _ => bondStrength_nonneg x y hk _,
    fun _ _ e => monotone_bondStrength x y hk (put_mono M le_rfl e)⟩, ?_⟩
  intro u v
  simp only [strengths, put_inf, put_sup]
  exact bondStrength_lattice x y hk _ _

theorem strengths_factor (K : E → ℝ) (b u : V → I) (e : E) :
    strengths M x y K b u e = bondStrength x y K (put M b 1) e *
      bondStrength x y 1 (put M 1 u) e := by
  simp only [strengths, bondStrength, radius_put M b u, Pi.one_apply]
  ring

theorem strengths_increased (hk : 0 ≤ K) (hj : K ≤ J) (hb : b ≤ c) :
    Increased (strengths M x y K b) (strengths M x y J c) := by
  have he (e : E) : bondStrength x y K (put M b 1) e ≤ bondStrength x y J (put M c 1) e := by
    refine (monotone_bondStrength x y hk (put_mono M hb le_rfl) e).trans ?_
    exact mul_le_mul_of_nonneg_right (hj e)
      (mul_nonneg (radius_nonneg _ _) (radius_nonneg _ _))
  refine ⟨(strengths_ferromagnetic M x y (hk.trans hj) c).continuous, ?_, ?_⟩
  · intro u e
    rw [strengths_factor, strengths_factor]
    exact mul_le_mul_of_nonneg_right (he e) (bondStrength_nonneg x y zero_le_one _ e)
  · intro u v h e
    simp only [Pi.sub_apply, strengths_factor, ← mul_sub]
    exact mul_le_mul_of_nonneg_right (he e)
      (sub_nonneg.mpr (monotone_bondStrength x y zero_le_one (put_mono M le_rfl h) e))

theorem signed_dominated (hk : 0 ≤ K) (b : V → I) (τ : V → Bool) :
    Dominated (strengths M x y K 1) (fun u => signedBond x y K M τ (put M b u)) := by
  have hd := signedBond_dominated x y M hk τ
  have hi := strengths_increased M x y hk le_rfl
    (show b ≤ 1 from fun i => (b i).property.2)
  refine ⟨hd.continuous.comp (continuous_put M b), fun u e => ?_, fun u v huv e => ?_⟩
  · exact (hd.absv _ e).trans (hi.le u e)
  · exact (hd.diff _ _ (put_mono M le_rfl huv) e).trans (hi.diff _ _ huv e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Tail
end
