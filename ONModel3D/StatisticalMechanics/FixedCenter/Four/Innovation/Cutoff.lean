module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation.Geometry
import Mathlib.Tactic

/-! A cutoff times a likelihood. The likelihood is compared only between
points where the cutoff is positive. Outside it there is no extension requirement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology NNReal

open Finset
variable {ι : Type} [DecidableEq ι] {m : ℕ} {Δ L B : ℝ}

variable {rev : Bool} {j : Fin m} {i : ι} {D F G χ : Sample m ι → ℝ}

theorem Control.of_cutoff
    (hχ : ∀ W, 0 ≤ χ W) (hB : 0 ≤ B) (hF : ∀ W, 0 ≤ F W)
    (hG : ∀ W, 0 < χ W → 0 ≤ G W ∧ G W ≤ B)
    (h₁ : ∀ᶠ r : ℝ in 𝓝 0, ∀ W, χ (shift rev j i r W) ≤ χ W + |r| * F W)
    (h₂ : ∀ᶠ r : ℝ in 𝓝 0, ∀ W, 0 < χ W → 0 < χ (shift rev j i r W) →
      G (shift rev j i r W) ≤ Real.exp (L*|r|) * G W) :
    Control rev j i L (fun W => χ W * G W) (fun W => B * F W) := by
  filter_upwards [h₁,h₂] with r hu hv W
  let U := shift rev j i r W
  have hp : 0 ≤ χ W * G W := by
    rcases (hχ W).eq_or_lt with h | h
    · rw [← h,zero_mul]
    exact mul_nonneg h.le (hG W h).1
  rcases (hχ U).eq_or_lt with h | h
  · change χ U * G U ≤ _
    rw [← h,zero_mul]
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le hp)
      (mul_nonneg (abs_nonneg _) (mul_nonneg hB (hF W)))
  have he : χ W * G U ≤ Real.exp (L*|r|) * (χ W * G W) := by
    rcases (hχ W).eq_or_lt with h' | h'
    · rw [← h',zero_mul,zero_mul,mul_zero]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hv W h' h) h'.le
  have ht := mul_le_mul_of_nonneg_left (hG U h).2 (mul_nonneg (abs_nonneg r) (hF W))
  refine (mul_le_mul_of_nonneg_right (hu W) (hG U h).1).trans ?_
  rw [add_mul]
  exact add_le_add he (ht.trans_eq (by ring))

theorem Control.of_log
    (hχ : ∀ W, 0 ≤ χ W) (hB : 0 ≤ B) (hF : ∀ W, 0 ≤ F W)
    (hG : ∀ W, 0 < χ W → 0 < G W ∧ G W ≤ B)
    (h₁ : ∀ᶠ r : ℝ in 𝓝 0, ∀ W, χ (shift rev j i r W) ≤ χ W + |r| * F W)
    (h₂ : ∀ᶠ r : ℝ in 𝓝 0, ∀ W, 0 < χ W → 0 < χ (shift rev j i r W) →
      Real.log (G (shift rev j i r W)) - Real.log (G W) ≤ L*|r|) :
    Control rev j i L (fun W => χ W * G W) (fun W => B * F W) := by
  refine Control.of_cutoff hχ hB hF (fun W h => ⟨(hG W h).1.le,(hG W h).2⟩) h₁ ?_
  filter_upwards [h₂] with r hr W h h'
  have he := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp (hr W h h'))
  rwa [Real.exp_add,Real.exp_log (hG _ h').1,Real.exp_log (hG _ h).1] at he

theorem Control.mul_invariant (hc : Control rev j i L D F)
    (hG : ∀ W, 0 ≤ G W) (he : ∀ W r, G (shift rev j i r W) = G W) :
    Control rev j i L (fun W => G W * D W) (fun W => G W * F W) := by
  filter_upwards [hc] with r hr W
  rw [he]
  exact (mul_le_mul_of_nonneg_left (hr W) (hG W)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation
end
