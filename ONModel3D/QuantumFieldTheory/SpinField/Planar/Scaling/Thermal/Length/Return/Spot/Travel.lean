module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Charge.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Charge.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Value
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Motion.Travel

/-! The cost of translating one part of a separated magnetic word
is bounded by the two reflected words in the same temperature row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Discrete

open NonGaussian
open Harmonic hiding value
open Collision (State)
open Collision.Spot (Simple value)
open QFTInfra.LatticeMaximalCorrelation (Normal)

section
variable {ι : Type} [Fintype ι] {ν : State} {q : ι → Label} {x : ι → Site} {t C : ℝ}

theorem value_nonneg (hν : Active ν) (ht : 0 ≤ t)
    (q : ι → Label) (x : ι → Site) : 0 ≤ value ν t q x :=
  mul_nonneg (pow_nonneg ht _) (hν.kernel_nonneg _ _ _)

/-- The number of positive labels need not be specified in advance. -/
theorem value_bound (hν : Active ν) (ht : 0 ≤ t)
    (hq : Simple q) (hC : 0 ≤ C)
    (h : ∀ i j, q i = .plus → q j = .minus → t^2 * twoPoint ν (x i - x j) ≤ C) :
    0 ≤ value ν t q x ∧ value ν t q x ≤
      ((Fintype.card ι).factorial : ℝ) * (1+C)^Fintype.card ι := by
  refine ⟨value_nonneg hν ht _ _,?_⟩
  obtain ⟨P,N,hl,hp,hn,he⟩ := hq.lists ν t x
  have hc : P.length ≤ Fintype.card ι := hl ▸ Nat.le_add_right _ _
  rw [he]
  refine (hν.scaled_siteMoment_le t P N hC ?_).trans
    (mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hc)) ?_ (by positivity) (by positivity))
  · intro u hu v hv
    obtain ⟨i,hi,rfl⟩ := hp _ hu
    obtain ⟨j,hj,rfl⟩ := hn _ hv
    exact h i j hi hj
  · exact (pow_le_pow_left₀ hC (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right hC) hc)

end

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {ν : State} {r t A B : ℝ} {q : ι → Label} {s : κ → Label} {x : ι → Site} {y : κ → Site}

/-- Reflect the translated side across the inner plane. A uniform bound
for each separated reflected word suffices for the whole displacement. -/
theorem travel (hν : Active ν) (hr : 0 ≤ r) (ht : 0 < t)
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
  have hs := Collision.Spot.Motion.scaled_sqrt hr (hν.kernel_nonneg ..) (hν.kernel_nonneg ..) hu hv
  have hw := hν.travel (above x hp) (j := j) (above Y he) 0 m q s
  rw [value, value, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hr _), Fintype.card_sum]
  refine (mul_le_mul_of_nonneg_left hw (pow_nonneg hr _)).trans ?_
  rw [mul_left_comm, mul_left_comm (r ^ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (div_le_div_of_nonneg_left (by positivity) ht hj) hs
      (mul_nonneg (pow_nonneg hr _) (Real.sqrt_nonneg _)) (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Discrete
