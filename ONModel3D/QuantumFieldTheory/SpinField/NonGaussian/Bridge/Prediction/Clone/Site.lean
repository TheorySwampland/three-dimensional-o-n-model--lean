module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Falling

/-! A site derivative sums the labelled deletions on its fibre and
divides by the initial number of clones. The evaluation works with
unequal sets of unused labels in the two copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone

open Wick
open scoped ComplexConjugate
variable {I L : Type} [DecidableEq I] [DecidableEq L] [Fintype I] [Fintype L]

def coefficient (π : L → I) (m : ℕ) (i : I) (a : L) : ℂ :=
  if π a = i then (m:ℂ)⁻¹ else 0

def front (π : L → I) (m : ℕ) (i : I) := first (coefficient π m i)
def back (π : L → I) (m : ℕ) (i : I) := second (coefficient π m i)

def marked (π : L → I) (m : ℕ) (p q : I → ℕ) : Pair L := fun t =>
  if count π t.1 + q = count π t.2 + p then
    (normal m (count π t.1) * falling m (count π t.2) q : ℝ) else 0

variable {π : L → I} {S T : Finset L} {i : I} {m : ℕ} {a : L}

omit [Fintype L] [DecidableEq L] in
theorem marked_zero (π : L → I) (m : ℕ) : marked π m 0 0 = radial π m := by
  funext t
  simp [marked,radial,falling_zero]

omit [Fintype I] in
theorem front_apply (π : L → I) (m : ℕ) (i : I) (Z : Pair L) (S T : Finset L) :
    front π m i Z (S,T) = (m:ℂ)⁻¹ * ∑ a ∈ fiber π S i, Z (S.erase a,T) := by
  simp only [front,first_apply,diff,coefficient,ite_mul,zero_mul,
    ← Finset.sum_filter,fiber,Finset.mul_sum]

omit [Fintype I] in
theorem back_apply (π : L → I) (m : ℕ) (i : I) (Z : Pair L) (S T : Finset L) :
    back π m i Z (S,T) = (m:ℂ)⁻¹ * ∑ b ∈ fiber π T i, Z (S,T.erase b) := by
  simp only [back,second_apply,diff,coefficient,ite_mul,zero_mul,
    ← Finset.sum_filter,fiber,Finset.mul_sum]

omit [Fintype L] in
theorem front_factor (hm : 0 < m) (ha : a ∈ fiber π S i)
    (p q : I → ℕ) (T : Finset L) :
    (count π S i:ℂ) * marked π m p q (S.erase a,T) =
      (m:ℂ) * marked π m (p+single i) q (S,T) := by
  obtain ⟨hh,he⟩ := mem_fiber.mp ha
  have h : count π (S.erase a) + q = count π T + p ↔
      count π S + q = count π T + (p+single i) := by
    rw [← count_erase hh he,add_right_comm (count π (S.erase a)),← add_assoc,add_left_inj]
  simp only [marked,h]
  split
  · have hn := congrArg Complex.ofReal (normal_erase hm hh he)
    push_cast at hn ⊢
    rw [← mul_assoc,← mul_assoc,hn]
  simp

omit [Fintype L] in
theorem back_factor (hm : 0 < m) (ha : a ∈ fiber π T i)
    (p q : I → ℕ) (S : Finset L) :
    (count π T i:ℂ) * marked π m p q (S,T.erase a) =
      (m:ℂ) * marked π m p (q+single i) (S,T) := by
  obtain ⟨hh,he⟩ := mem_fiber.mp ha
  have h : count π S + q = count π (T.erase a) + p ↔
      count π S + (q+single i) = count π T + p := by
    rw [← count_erase hh he,add_right_comm (count π (T.erase a)),← add_assoc,add_left_inj]
  simp only [marked,h]
  split
  · rw [← count_erase hh he,falling_step,Pi.add_apply,single,Pi.single_eq_same]
    push_cast
    have hp : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
  simp

omit [DecidableEq I] [DecidableEq L] [Fintype I] [Fintype L] in
private theorem at_site (hm : 0 < m) {D : Finset L} {f : L → ℂ} {b : ℂ}
    (hd : D.card = 0 → b = 0)
    (h : ∀ x ∈ D, (D.card:ℂ) * f x = (m:ℂ)*b) :
    (m:ℂ)⁻¹ * ∑ x ∈ D, f x = b := by
  by_cases h₀ : D.card = 0
  · rw [hd h₀,Finset.card_eq_zero.mp h₀,Finset.sum_empty,mul_zero]
  have he := Finset.sum_congr rfl h
  rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at he
  rw [mul_left_cancel₀ (Nat.cast_ne_zero.mpr h₀) he,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne')]

theorem front_marked (π : L → I) (hm : 0 < m) (i : I) (p q : I → ℕ) :
    front π m i (marked π m p q) = marked π m (p+single i) q := by
  funext ⟨S,T⟩
  rw [front_apply]
  refine at_site hm ?_ (fun _ ha => front_factor hm ha p q T)
  intro hz
  change count π S i = 0 at hz
  simp only [marked]
  split
  · next h =>
    have hi := congrFun h i
    simp only [Pi.add_apply,single,Pi.single_eq_same] at hi
    simp [falling_vanish (m := m) (q := q) (show count π T i < q i by omega)]
  simp

theorem back_marked (π : L → I) (hm : 0 < m) (i : I) (p q : I → ℕ) :
    back π m i (marked π m p q) = marked π m p (q+single i) := by
  funext ⟨S,T⟩
  rw [back_apply]
  refine at_site hm ?_ (fun _ ha => back_factor hm ha p q S)
  intro hz
  change count π T i = 0 at hz
  have h : count π T i < (q+single i) i := by
    rw [Pi.add_apply,single,Pi.single_eq_same,hz]; omega
  simp [marked,falling_vanish (m := m) h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone
end
