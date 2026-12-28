module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Interpolation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real product error and the common-box error may decay faster
than every prescribed power. The preliminary volume and moment losses
are fixed after the coefficient order is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset Filter PowerSeries
open Meet.Sparse

theorem Raw.power {O : Type} {s : Finset O} {q : O → ℝ} {z : O → Thread.Chain Direction}
    {a : ℝ} {d A i k : ℕ}
    (h : Raw s q z i k (a^d)⁻¹ (a^((d*(13*k+9)+A)*2)))
    (ha : 0 < a) (h₁ : a ≤ 1)
    (hM : (18+Real.exp 1+(k+1:ℝ)) * a^d ≤ 1) :
    ∑ x ∈ s, q x * |coeff k ((z x).defect i)| ≤ a^A := by
  have h₀ : 18+Real.exp 1+(k+1:ℝ) ≤ (a^d)⁻¹ := by
    rwa [← one_div, le_div_iff₀ (pow_pos ha d)]
  rw [pow_mul a _ 2] at h
  refine (h.bound (pow_pos ha _) (pow_le_one₀ ha.le h₁)
    (by linarith only [h₀, Real.exp_pos 1])
    (by linarith only [h₀, Real.exp_pos 1, Nat.cast_nonneg (α := ℝ) k])
    (by linarith only [h₀, Nat.cast_nonneg (α := ℝ) k])).trans_eq ?_
  rw [inv_pow, ← pow_mul, pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_pos ha _).ne', one_mul]

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {H : ι → History}
    {v : ∀ s, Fixed.Axis (H s)}

/-- The common input experiment can vary with the path step and the
requested precision. The exponent d for its cost is fixed first.
The crude bound on the four densities can depend on both orders. -/
structure Barriers (l : Filter ι) (a : ι → ℝ) (H : ι → History)
    (v : ∀ s, Fixed.Axis (H s)) : Prop where
  box : ∀ k, ∃ d : ℕ, 0 < d ∧ ∀ A : ℕ, ∀ᶠ s in l, ∀ i < (H s).length,
    Raw (H s).law.atoms (H s).law.q (v s).rows i k (a s^d)⁻¹ (a s^A)
  initial : ∀ k p : ℕ, ∃ d : ℕ, ∀ᶠ s in l, ∀ i < (H s).length,
    Initial (H s).law.atoms (H s).law.q (v s).rows i k p (a s^d)⁻¹

theorem Barriers.separation (h : Barriers l a H v) (ha : Meet.PositiveScale l a) (k A : ℕ) :
    ∀ᶠ s in l, ∀ i < (H s).length, ∑ x ∈ (H s).law.atoms,
      (H s).law.q x * |coeff k (((v s).rows x).defect i)| ≤ a s^A := by
  obtain ⟨d,hd,hb⟩ := h.box k
  have ht := (ha.zero.pow d).const_mul (18+Real.exp 1+(k+1:ℝ))
  rw [zero_pow hd.ne', mul_zero] at ht
  filter_upwards [ha.pos, ha.zero.eventually_le_const zero_lt_one, ht.eventually_le_const zero_lt_one,
    hb ((d*(13*k+9)+A)*2)] with s hs hu ht hv i hi
  exact (hv i hi).power hs hu ht

theorem Barriers.moment (h : Barriers l a H v) (ha : Meet.PositiveScale l a) (k p A : ℕ) :
    ∀ᶠ s in l, ∀ i < (H s).length, ∑ x ∈ (H s).law.atoms,
      (H s).law.q x * |coeff k (((v s).rows x).defect i)|^(p+1) ≤ a s^A := by
  obtain ⟨d,hd⟩ := h.initial k ((2*p+1)*2)
  have ht := ha.zero.const_mul ((2:ℝ)^(2*p+1))
  rw [mul_zero] at ht
  filter_upwards [ha.pos, hd, ht.eventually_le_const zero_lt_one,
    h.separation ha k (d+1+2*A)] with s hs hi ht he i hu
  exact (hi i hu).precise (H s).law.right hs ht (he i hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
