module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Transfer.Gram
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bit.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Replace the discarded coordinates by uniform weights in each
retained configuration. A pointwise ratio bound controls the amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail

open Matrix

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B]

def uniformized (p : Matrix (A × B) E ℝ) : Matrix (A × B) E ℝ :=
  .of fun x z => (∑ b, p (x.1,b) z) / Fintype.card B

omit [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq B] in
theorem uniformized_nonneg {p : Matrix (A × B) E ℝ} (hp : ∀ x z, 0 ≤ p x z)
    (x : A × B) (z : E) : 0 ≤ uniformized p x z :=
  div_nonneg (Finset.sum_nonneg fun _ _ => hp _ _) (by positivity)

omit [DecidableEq A] [DecidableEq B] in
theorem sum_uniformized [Nonempty B] (p : Matrix (A × B) E ℝ) :
    (∑ z, ∑ x, uniformized p x z) = ∑ z, ∑ x, p x z := by
  simp only [uniformized, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_const, nsmul_eq_mul]
  have hh : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ => by
    rw [mul_comm, Finset.card_univ, div_mul_cancel₀ _ hh.ne']

omit [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq B] in
private theorem uniform_ratio [Nonempty B] {p : Matrix (A × B) E ℝ} {d : ℝ}
    (h : ∀ a z b b', p (a,b) z ≤ Real.exp (2*d) * p (a,b') z) (x : A × B) (z : E) :
    p x z ≤ Real.exp (2*d) * uniformized p x z ∧
      uniformized p x z ≤ Real.exp (2*d) * p x z := by
  obtain ⟨a,b⟩ := x
  have hc : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [uniformized, of_apply]
  constructor
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ hc).mpr
    have hh := Finset.sum_le_sum (s := Finset.univ) fun c _ => h a z b c
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum,
      mul_comm (p (a,b) z)] using hh
  · apply (div_le_iff₀ hc).mpr
    have hh := Finset.sum_le_sum (s := Finset.univ) fun c _ => h a z c b
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card B : ℝ)]
      using hh

theorem uniform_gram [Nonempty B] {p : Matrix (A × B) E ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hp : ∀ x z, 0 ≤ p x z) (hn : ∑ z, ∑ x, p x z = 1)
    (h : ∀ a z b b', p (a,b) z ≤ Real.exp (2*d) * p (a,b') z) :
    Close (4*d) (p.map Real.sqrt * (p.map Real.sqrt)ᵀ)
      ((uniformized p).map Real.sqrt * ((uniformized p).map Real.sqrt)ᵀ) := by
  let q := uniformized p
  have hq : ∀ x z, 0 ≤ q x z := uniformized_nonneg hp
  have hm : ∑ z, ∑ x, q x z = 1 := (sum_uniformized p).trans hn
  have hc := Close.gram (p.map Real.sqrt) (q.map Real.sqrt)
    (by simp only [Matrix.map_apply, Real.sq_sqrt (hp _ _), hn])
    (by simp only [Matrix.map_apply, Real.sq_sqrt (hq _ _), hm])
  apply hc.mono
  simp only [Matrix.map_apply]
  have hs (x : A × B) (z : E) :
      (Real.sqrt (p x z) - Real.sqrt (q x z)) ^ 2 ≤ d^2 * (p x z + q x z) := by
    have h₀ := uniform_ratio h x z
    nlinarith only [Plane.Bit.deficit (hp x z) (hq x z) h₀.1 h₀.2,
      Real.sq_sqrt (hp x z), Real.sq_sqrt (hq x z)]
  have hh : (∑ z, ∑ x, (Real.sqrt (p x z) - Real.sqrt (q x z)) ^ 2) ≤ 2*d^2 := by
    refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun x _ => hs x z).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hn, hm]
    ring
  have ht : Real.sqrt (∑ z, ∑ x, (Real.sqrt (p x z) - Real.sqrt (q x z)) ^ 2) ≤ 2*d := by
    refine (Real.sqrt_le_sqrt (hh.trans ?_)).trans_eq (Real.sqrt_sq (mul_nonneg zero_le_two hd))
    nlinarith only [sq_nonneg d]
  linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail
end
