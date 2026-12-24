module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Kernel
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Rise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The derivative of the logarithm of the partition function in one amplitude is
larger in a finite box with positive exterior signs than in infinite volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open Filter MeasureTheory Function
open Color hiding climb rise
open Directional (adjacent)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Mark (signMean signSum mass)
open scoped Topology Classical

variable {β s : ℝ} {a : Site → ℝ} {Λ Ω : Finset Site} {x : Site}

theorem signMean_sum {V ι : Type} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (ℓ a : V → ℝ)
    (S : Finset ι) (c : ι → ℝ) (F : ι → (V → ℤˣ) → ℝ) :
    signMean J ℓ (fun u => ∑ i ∈ S, c i * F i u) a = ∑ i ∈ S, c i * signMean J ℓ (F i) a := by
  simp only [signMean, signSum, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => by ring

theorem signMean_add {V : Type} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (ℓ a : V → ℝ)
    (c : ℝ) (F G : (V → ℤˣ) → ℝ) : signMean J ℓ (fun u => c * F u + G u) a =
      c * signMean J ℓ F a + signMean J ℓ G a := by
  simp only [signMean, signSum, add_mul, Finset.sum_add_distrib, add_div, Finset.mul_sum,
    Finset.sum_div]
  exact congrArg (· + _) (Finset.sum_congr rfl fun u _ => by ring)

/-- The torque with arbitrary exterior signs has the strain as its mean. -/
theorem sample_torque (hx : x ∈ Λ) (β s : ℝ) (a : Site → ℝ) (τ : Site → Bool) :
    Frozen.sample Λ (Frozen.bond β a) (Frozen.site s a) τ (torque β s a x) =
      strain (inner β Λ) (outer β s Λ (tinted τ a)) (within Λ a) ⟨x, hx⟩ := by
  rw [sample_eq, strain]
  have h : (fun u : ↥Λ → ℤˣ => torque β s a x (filled τ u)) = fun u =>
      outer β s Λ (tinted τ a) ⟨x, hx⟩ * word (Pi.single ⟨x, hx⟩ 1) u +
        ∑ j : ↥Λ, (inner β Λ ⟨x, hx⟩ j * within Λ a j) *
          word (Pi.single ⟨x, hx⟩ 1 + Pi.single j 1) u := by
    funext u
    have h1 : ∑ j : ↥Λ, (inner β Λ ⟨x, hx⟩ j * within Λ a j) *
        word (Pi.single ⟨x, hx⟩ 1 + Pi.single j 1) u =
          β * ∑ z ∈ adjacent x with z ∈ Λ, a z * (sign (filled τ u x) * sign (filled τ u z)) := by
      rw [← sum_coupling β Λ x fun z => a z * (sign (filled τ u x) * sign (filled τ u z))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [word_add, word_single, word_single, sign_filled hx, sign_filled j.property]
      exact mul_assoc _ _ _
    have h2 : ∑ z ∈ adjacent x \ Λ, a z * (sign (filled τ u x) * sign (filled τ u z)) =
        sign (filled τ u x) * ∑ z ∈ adjacent x \ Λ, tinted τ a z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      have h3 : filled τ u z = τ z := Frozen.merge_out _ _ (Finset.mem_sdiff.mp hz).2
      rw [h3, tinted]
      ring
    have h4 : outer β s Λ (tinted τ a) ⟨x, hx⟩ = s + β * ∑ z ∈ adjacent x \ Λ, tinted τ a z := by
      rw [Finset.mul_sum]
      rfl
    have h5 : ∑ z ∈ adjacent x, a z * (sign (filled τ u x) * sign (filled τ u z)) =
        sign (filled τ u x) * ∑ z ∈ adjacent x, a z * sign (filled τ u z) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [h1, h4, word_single, ← sign_filled hx τ, torque, mul_add, mul_left_comm, ← h5,
      ← Finset.sum_filter_add_sum_filter_not (adjacent x) (· ∈ Λ)
        fun z => a z * (sign (filled τ u x) * sign (filled τ u z)), ← Finset.sdiff_eq_filter, h2]
    ring
  rw [h, signMean_add, signMean_sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => mul_assoc _ _ _)

/-- The force in infinite volume is at most the force in a box. -/
theorem force_le_plusBox (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (hx : x ∈ Λ) :
    force β s a x ≤ plusBox β s a Λ (torque β s a x) := by
  have h1 (τ : Site → Bool) : Frozen.sample Λ (Frozen.bond β a) (Frozen.site s a) τ
      (torque β s a x) ≤ plusBox β s a Λ (torque β s a x) := by
    rw [sample_torque hx, ← strain_box hx]
    refine strain_mono (inner_nonneg hβ) (fun i => ?_) (fun i => ha i.val) _
    refine abs_outer_le hβ (abs_of_nonneg hs).le (fun z => ?_) i
    rw [tinted, abs_mul, Frozen.sign_abs, one_mul, abs_of_nonneg (ha z)]
  rw [force_eq]
  refine le_of_tendsto (tendsto_plusBox hβ ha s (continuous_torque β s a x)) ?_
  filter_upwards [eventually_ge_atTop Λ] with Ω hΩ
  have h2 := Frozen.sample_consistent hΩ (Frozen.bond β a) (Frozen.site s a) (fun _ => true)
    (torque β s a x)
  refine (le_of_eq h2.symm).trans ?_
  exact (plusBox_mono_of_le β s a Ω h1).trans_eq (plusBox_const β s a Ω _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
