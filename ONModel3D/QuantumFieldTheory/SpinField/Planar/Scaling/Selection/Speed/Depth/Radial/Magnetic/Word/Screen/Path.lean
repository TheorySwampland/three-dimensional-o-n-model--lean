module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Step

/-! Propagate arbitrarily small errors from the reduced strip experiments to the formal rows of a full prefix history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen

open WordJet Meet.Sparse Finset Filter PowerSeries Real
open WordJet.Shield (Neighborhood Initial)
open scoped Classical
variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {H : ι → History}
    {v : ∀ s, Fixed.Axis (H s)} {k p A B : ℕ}

structure Path (l : Filter ι) (a : ι → ℝ) (H : ι → History)
    (v : ∀ s, Fixed.Axis (H s)) : Prop where
  strips : ∀ k, ∃ d : ℕ, 0 < d ∧ ∀ A : ℕ, ∀ᶠ s in l, ∀ i < (H s).length,
    (∀ x ∈ (H s).law.atoms, ((v s).rows x).defect i = 0) ∨
    Step (H s).law.atoms (H s).law.q (v s).rows i k (a s^d)⁻¹ (a s^A)
  initial : ∀ k p : ℕ, ∃ d : ℕ, ∀ᶠ s in l, ∀ i < (H s).length,
    Initial (H s).law.atoms (H s).law.q (v s).rows i k p (a s^d)⁻¹

theorem Path.separation (h : Path l a H v) (ha : Meet.PositiveScale l a) (k A : ℕ) :
    ∀ᶠ s in l, ∀ i < (H s).length, ∑ x ∈ (H s).law.atoms,
      (H s).law.q x * |coeff k (((v s).rows x).defect i)| ≤ a s^A := by
  obtain ⟨d,hd,hb⟩ := h.strips k
  have ht := (ha.zero.pow d).const_mul (18+exp 1+(k+1:ℝ))
  rw [zero_pow hd.ne',mul_zero] at ht
  filter_upwards [ha.pos,ha.zero.eventually_le_const zero_lt_one,
    ht.eventually_le_const zero_lt_one,hb ((d*(13*k+9)+A)*2)] with s hs hu ht hv i hi
  have h₀ : 18+exp 1+(k+1:ℝ) ≤ (a s^d)⁻¹ := by
    rwa [← one_div, le_div_iff₀ (pow_pos hs d)]
  rcases hv i hi with he|he
  · rw [sum_eq_zero (fun x hx => by rw [he x hx,map_zero,abs_zero,mul_zero])]
    exact (pow_pos hs _).le
  rw [pow_mul (a s) _ 2] at he
  refine (he.bound (pow_pos hs _) (pow_le_one₀ hs.le hu)
    (by linarith only [h₀,exp_pos 1])
    (by linarith only [h₀,exp_pos 1,Nat.cast_nonneg (α := ℝ) k])
    (by linarith only [h₀,Nat.cast_nonneg (α := ℝ) k])).trans_eq ?_
  rw [inv_pow,← pow_mul,pow_add,← mul_assoc,inv_mul_cancel₀ (pow_pos hs _).ne',one_mul]

theorem Path.moment (h : Path l a H v) (ha : Meet.PositiveScale l a) (k p A : ℕ) :
    ∀ᶠ s in l, ∀ i < (H s).length, ∑ x ∈ (H s).law.atoms,
      (H s).law.q x * |coeff k (((v s).rows x).defect i)|^(p+1) ≤ a s^A := by
  obtain ⟨d,hd⟩ := h.initial k ((2*p+1)*2)
  have ht := ha.zero.const_mul ((2:ℝ)^(2*p+1))
  rw [mul_zero] at ht
  filter_upwards [ha.pos,hd,ht.eventually_le_const zero_lt_one,
    h.separation ha k (d+1+2*A)] with s hs hi ht he i hu
  exact (hi i hu).precise (H s).law.right hs ht (he i hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end
