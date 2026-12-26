module

public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Geometric
public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Sum
import Mathlib.Tactic

/-! Finite and infinite determinant products as absolutely summable character expansions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock

open Finset MeasureTheory Filter Restriction Rotor
open scoped Topology Matrix

variable {N d : ℕ+} {a : Occupation} {g : H N}

variable {z : Mode → ℂ} {r : ℝ}

theorem factors (hz : ∀ k, ‖z k‖ < 1) (g : H N) :
    ∃ f : Mode → ℕ → ℂ, (∀ k, f k 0 = 1) ∧
      (∀ k, HasSum (f k) (1 - z k • W g).det⁻¹) ∧
      ∀ a : Occupation, a.prod f = (a.prod fun k n => z k ^ n) * character a g := by
  obtain ⟨u, P, Q, hu, hPQ, hQP, h⟩ := diagonal g
  refine ⟨fun k n => z k ^ n * homogeneous u n, fun k => ?_,
    fun k => determinant_sum hu hPQ hQP h (hz k), fun a => ?_⟩
  · simp only [pow_zero, one_mul, homogeneous_zero]
  · rw [Finsupp.prod_mul, character_product hPQ hQP h]

theorem heat_prod (r : ℝ) (a : Occupation) :
    (∏ k ∈ a.support, Real.exp (-r * (2 * Real.pi * Energy.length k)) ^ a k) =
      Real.exp (-r * frequency a) := by
  simp only [← Real.exp_mul_natCast, ← Real.exp_sum, mul_assoc, ← mul_sum, Energy.frequency_eq]

theorem norm_lt (hr : 0 < r)
    (hz : ∀ k, ‖z k‖ = Real.exp (-r * (2 * Real.pi * Energy.length k))) (k : Mode) :
    ‖z k‖ < 1 := by
  have hk := lt_of_lt_of_le zero_lt_one (Energy.length_ge k)
  rw [hz, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hr) (by positivity)

theorem norm_weight (hz : ∀ k, ‖z k‖ = Real.exp (-r * (2 * Real.pi * Energy.length k)))
    (a : Occupation) : ‖a.prod fun k n => z k ^ n‖ = Real.exp (-r * frequency a) := by
  simp only [Finsupp.prod, norm_prod, norm_pow, hz, heat_prod]

theorem norm_term (hz : ∀ k, ‖z k‖ = Real.exp (-r * (2 * Real.pi * Energy.length k)))
    (g : H N) (a : Occupation) :
    ‖(a.prod fun k n => z k ^ n) * character a g‖ ≤
      Energy.envelope N.val a * Real.exp (-r * frequency a) := by
  rw [norm_mul, norm_weight hz, mul_comm]
  exact mul_le_mul_of_nonneg_right (character_bound a g) (Real.exp_pos _).le

theorem summable (hr : 0 < r)
    (hz : ∀ k, ‖z k‖ = Real.exp (-r * (2 * Real.pi * Energy.length k))) (g : H N) :
    Summable (fun a : Occupation => (a.prod fun k n => z k ^ n) * character a g) :=
  (Energy.summable_real N.val hr).of_norm_bounded (norm_term hz g)

theorem finite (hr : 0 < r)
    (hz : ∀ k, ‖z k‖ = Real.exp (-r * (2 * Real.pi * Energy.length k))) (g : H N)
    (s : Finset Mode) :
    (∏ k ∈ s, (1 - z k • W g).det⁻¹) = ∑' a : {a : Occupation // a.support ⊆ s},
      (a.val.prod fun k n => z k ^ n) * character a.val g := by
  obtain ⟨f, hf, hs, he⟩ := factors (norm_lt hr hz) g
  have h := Energy.finite_prod f hf ((summable hr hz g).congr fun a => (he a).symm) s
  simpa only [he, fun k => (hs k).tsum_eq] using h

theorem euler (hr : 0 < r)
    (hz : ∀ k, ‖z k‖ = Real.exp (-r * (2 * Real.pi * Energy.length k))) (g : H N) :
    HasProd (fun k => (1 - z k • W g).det⁻¹)
      (∑' a : Occupation, (a.prod fun k n => z k ^ n) * character a g) := by
  obtain ⟨f, hf, hs, he⟩ := factors (norm_lt hr hz) g
  have h := Energy.euler_prod f hf ((summable hr hz g).congr fun a => (he a).symm)
  simpa only [he, fun k => (hs k).tsum_eq] using h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock
end
