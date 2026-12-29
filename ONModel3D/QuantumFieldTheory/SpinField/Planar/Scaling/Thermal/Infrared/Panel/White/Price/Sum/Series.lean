module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Sum.Count
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Restore the row scale on each cardinality class, then sum
the geometric bound without charging the empty configuration. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price

open Finset
variable {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
theorem recover (I : Finset ι) (W : Finset ι → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (k : ℕ) (V : Finset ι → ℝ) (hw : ∀ S ∈ I.powersetCard k, W S ≤ (k:ℝ)^k * V S)
    (hc : (k.factorial:ℝ) * (∑ S ∈ I.powersetCard k, V S) ≤ A^k) :
    (∑ S ∈ I.powersetCard k, W S) ≤ (A*Real.exp 1)^k := by
  have h : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine (sum_le_sum hw).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ((le_div_iff₀' h).mpr hc) (by positivity)).trans ?_
  rw [show (k:ℝ)^k * (A^k / k.factorial) = A^k * ((k:ℝ)^k / k.factorial) by ring,
    mul_pow,← Real.exp_natCast_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg k) k)
    (pow_nonneg ha _)

private theorem tail (x : ℝ) (hx : 0 ≤ x) (he : x ≤ 1/2) (n : ℕ) :
    ∑ k ∈ range n, x^(k+1) ≤ 2*x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [sum_range_succ',pow_one]
    simp_rw [pow_succ' x (_+1),← mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left ih hx) le_rfl).trans
      (by nlinarith only [mul_le_mul_of_nonneg_left he hx])

theorem positive_sum (I : Finset ι) (W : Finset ι → ℝ) {x : ℝ}
    (hx : 0 ≤ x) (he : x ≤ 1/2)
    (hb : ∀ k : ℕ, 1 ≤ k → ∑ S ∈ I.powersetCard k, W S ≤ x^k) :
    ∑ S ∈ I.powerset.erase ∅, W S ≤ 2*x := by
  have hm (S : Finset ι) (hS : S ∈ I.powerset.erase ∅) :
      S.card ∈ range (I.card+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card
      (mem_powerset.mp (mem_of_mem_erase hS))))
  rw [← sum_fiberwise_of_maps_to hm,sum_range_succ']
  have h₀ : {S ∈ I.powerset.erase ∅ | S.card = 0} = ∅ := by
    ext
    simp
    exact fun h _ => h
  rw [h₀,sum_empty,add_zero]
  refine (sum_le_sum ?_).trans (tail x hx he _)
  intro k _
  have h₁ : {S ∈ I.powerset.erase ∅ | S.card = k+1} = I.powersetCard (k+1) := by
    ext S
    simp only [mem_filter, mem_erase, mem_powerset, mem_powersetCard]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨(card_pos.mp (by omega)).ne_empty,h.1⟩,h.2⟩⟩
  rw [h₁]
  exact hb _ (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price
