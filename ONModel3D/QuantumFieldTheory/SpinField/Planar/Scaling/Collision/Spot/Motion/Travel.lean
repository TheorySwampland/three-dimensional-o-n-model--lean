module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Definition

/-! The two sides of a cut may have different numbers of labels.
Their reflected words use twice the original numbers, so the geometric
mean has exactly the field unit of the joined word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Motion

open NonGaussian Harmonic
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {ν : State} {r t A B : ℝ} {q : ι → Label} {s : κ → Label} {x : ι → Site} {y : κ → Site}

private theorem scaled_sqrt {a b : ℕ} {X Y : ℝ} (hr : 0 ≤ r) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (ha : r ^ (a+a) * X ≤ A) (hb : r ^ (b+b) * Y ≤ B) :
    r ^ (a+b) * Real.sqrt (X * Y) ≤ Real.sqrt (A * B) := by
  have h := Real.sqrt_le_sqrt (mul_le_mul ha hb (mul_nonneg (pow_nonneg hr _) hY)
    ((mul_nonneg (pow_nonneg hr _) hX).trans ha))
  rw [mul_mul_mul_comm, ← pow_add, add_add_add_comm a a b b, pow_add,
    Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (pow_nonneg hr _)] at h
  exact h

/-- Reflect the translated side across the inner plane. A uniform bound
for each separated reflected word suffices for the whole displacement. -/
theorem travel (hν : IsFreeBoundaryState betaChi ν) (hr : 0 ≤ r) (ht : 0 < t)
    {n : Normal} {d : ℤ} {j : ℕ} (hj : t ≤ 2*j+1) (hx : Scale.Gap x t) (hy : Scale.Gap y t)
    (hp : ∀ i, (d:ℝ) + t ≤ n.ht (x i)) (hn : ∀ i, (n.ht (y i):ℝ) + 2*j + t ≤ d)
    (ha : ∀ u : ι ⊕ ι → Site, Scale.Gap u t →
      value ν r (Sum.elim q (Label.flip ∘ q)) u ≤ A)
    (hb : ∀ u : κ ⊕ κ → Site, Scale.Gap u t →
      value ν r (Sum.elim (Label.flip ∘ s) (Label.flip ∘ (Label.flip ∘ s))) u ≤ B)
    (m : ℕ) :
    |value ν r (Sum.elim q s) (Sum.elim x y) -
      value ν r (Sum.elim q s) (Sum.elim x fun i => (-(m:ℤ)) • n.v + y i)| ≤
      2 * ((m:ℝ) / t * Real.sqrt (A * B)) := by
  let Y := n.mirror (d-j) ∘ y
  have he (i) : (d:ℝ) + t ≤ n.ht (Y i) := by
    simp only [Y, Function.comp_apply, n.ht_mirror]
    push_cast
    linarith only [hn i]
  have hY : Scale.Gap Y t := fun i k hik =>
    (hy i k hik).trans_eq ((n.mirror_isometry (d-j)).dist_eq _ _).symm
  have above {α : Type} (w : α → Site) (hw : ∀ i, (d:ℝ) + t ≤ n.ht (w i)) :
      Word.Above n d w := fun i => by
    exact_mod_cast (le_add_of_nonneg_right ht.le).trans (hw i)
  have hu := ha _ (Word.diagonal_gap hx hp)
  have hv := hb _ (Word.diagonal_gap hY he)
  rw [value, Fintype.card_sum] at hu hv
  have hs := scaled_sqrt hr (kernel_nonneg hν ..) (kernel_nonneg hν ..) hu hv
  have hw := Word.travel hν (above x hp) (j := j) (above Y he) 0 m q s
  rw [value, value, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hr _), Fintype.card_sum]
  refine (mul_le_mul_of_nonneg_left hw (pow_nonneg hr _)).trans ?_
  rw [mul_left_comm, mul_left_comm (r ^ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (div_le_div_of_nonneg_left (by positivity) ht hj) hs
      (mul_nonneg (pow_nonneg hr _) (Real.sqrt_nonneg _)) (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Motion
