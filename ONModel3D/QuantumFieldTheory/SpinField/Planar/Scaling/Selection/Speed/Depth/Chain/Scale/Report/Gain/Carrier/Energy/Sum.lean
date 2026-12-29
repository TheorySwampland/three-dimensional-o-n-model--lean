module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Overlap
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite sums of likelihood-window representatives retain a common moment bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Reference
open Meet.Taylor (table)
open Interior (good sharp)
open scoped Classical

variable {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {W : Finset Site} {k : ℕ} {C : ℝ} {I J : Type*}

omit [MeasurableSingletonClass A] in
theorem sharp_add (s : Finset I) (F : I → (↥W → A) → ℝ) (y : ↥W → A) :
    sharp p q W (fun x => ∑ i ∈ s, F i x) y = ∑ i ∈ s, sharp p q W (F i) y := by
  by_cases h : good p q W y <;> simp [sharp, h]

variable [Fintype A]

theorem sharp_sum (hq : ∀ V x, 0 < entries q V x)
    (s : Finset I) (hk : 0 < k) (F G : I → (↥W → A) → ℝ)
    (h : ∀ i ∈ s, (table q hq W).mean (fun x => |sharp p q W (F i) x - G i x| ^ k) ≤ C) :
    (table q hq W).mean
      (fun x => |sharp p q W (fun y => ∑ i ∈ s, F i y) x - (∑ i ∈ s, G i x)| ^ k) ≤
        (s.card : ℝ) ^ k * C := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let P := table q hq W
  let U (i : I) (x : ↥W → A) := sharp p q W (F i) x - G i x
  change P.mean _ ≤ _
  simp only [sharp_add, ← sum_sub_distrib]
  have hpoint (x : ↥W → A) : |∑ i ∈ s, U i x| ^ (k + 1) ≤
      (s.card : ℝ) ^ k * ∑ i ∈ s, |U i x| ^ (k + 1) :=
    (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) _).trans
      (pow_sum_le_card_mul_sum_pow (fun i _ => abs_nonneg (U i x)) k)
  calc
    _ ≤ P.mean (fun x => (s.card : ℝ) ^ k * ∑ i ∈ s, |U i x| ^ (k + 1)) := P.mean_mono hpoint
    _ = (s.card : ℝ) ^ k * ∑ i ∈ s, P.mean (fun x => |U i x| ^ (k + 1)) := by
      rw [P.mean_const_mul, P.mean_sum]
    _ ≤ (s.card : ℝ) ^ k * ((s.card : ℝ) * C) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa only [sum_const, nsmul_eq_mul] using (sum_le_sum (s := s) fun i hi => h i hi)
    _ = _ := by rw [pow_succ]; ring_nf

theorem sharp_sum_prod [Fintype I] [Fintype J] (hq : ∀ V x, 0 < entries q V x)
    (hk : 0 < k) (F G : I → J → (↥W → A) → ℝ)
    (h : ∀ i j, (table q hq W).mean (fun x => |sharp p q W (F i j) x - G i j x| ^ k) ≤ C) :
    (table q hq W).mean
      (fun x => |sharp p q W (fun y => ∑ i, ∑ j, F i j y) x - (∑ i, ∑ j, G i j x)| ^ k) ≤
        ((Fintype.card I : ℝ) * Fintype.card J) ^ k * C := by
  have hs := sharp_sum hq (univ : Finset (I × J)) hk
    (fun ij => F ij.1 ij.2) (fun ij => G ij.1 ij.2) (fun ij _ => h ij.1 ij.2)
  simpa only [card_univ, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type] using hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
