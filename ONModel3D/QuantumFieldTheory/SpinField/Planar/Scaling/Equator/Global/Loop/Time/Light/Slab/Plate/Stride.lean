module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing a stride away from finitely many projected differences -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

/-- Each projected difference can exclude at most one geometric candidate,
so a list of seventeen candidates suffices for sixteen differences. -/
theorem stride {I : Type*} [Fintype I] (hn : Fintype.card I ≤ 16)
    (S m : ℕ) (_hs : 0 < S) (hm : 0 < m) (f : I → ℤ) :
    ∃ p : ℕ, 16*S ≤ p ∧ p ≤ 256^16*(16*S) ∧
      ∀ i, 4*|f i| ≤ (p : ℤ)*m ∨ 32*(p : ℤ)*m ≤ |f i| := by
  classical
  let p (k : Fin 17) := (16*S)*256^k.val
  have hlo (k : Fin 17) : 16*S ≤ p k :=
    le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ (by decide))
  have hhi (k : Fin 17) : p k ≤ 256^16*(16*S) := by
    rw [mul_comm (256^16) (16*S)]
    exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide) (by omega : k.val ≤ 16))
  have hsep {k l : Fin 17} (hkl : k < l) : 256*p k ≤ p l := by
    calc
      _ = (16*S)*256^(k.val+1) := by simp only [p, pow_succ]; ring
      _ ≤ p l := Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide)
        (Nat.succ_le_of_lt hkl))
  by_contra h
  have hf (k : Fin 17) : ∃ i, ¬ (4*|f i| ≤ (p k : ℤ)*m ∨ 32*(p k : ℤ)*m ≤ |f i|) := by
    by_contra hk
    apply h
    refine ⟨p k,hlo k,hhi k,fun i => ?_⟩
    by_contra hi
    exact hk ⟨i,hi⟩
  choose bad hbad using hf
  have hdistinct {k l : Fin 17} (hkl : k < l) : bad k ≠ bad l := by
    intro he
    have hlow : |f (bad k)| < 32*(p k : ℤ)*m := lt_of_not_ge (not_or.mp (hbad k)).2
    have hhigh : (p l : ℤ)*m < 4*|f (bad k)| := by
      rw [he]
      exact lt_of_not_ge (not_or.mp (hbad l)).1
    have hp : (256 : ℤ)*(p k : ℤ) ≤ p l := by exact_mod_cast hsep hkl
    have hm' : (0 : ℤ) ≤ m := by exact_mod_cast hm.le
    have hlarge := mul_le_mul_of_nonneg_right hp hm'
    have hpos : 0 ≤ (p k : ℤ)*m := mul_nonneg (Int.natCast_nonneg _) hm'
    nlinarith only [hlow,hhigh,hlarge,hpos]
  have hinj : Function.Injective bad := by
    intro k l he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hdistinct hlt he
    · exact hdistinct hlt he.symm
  have hbadCard := (Fintype.card_le_of_injective bad hinj).trans hn
  norm_num at hbadCard

private theorem abs_term_le (x y z : ℤ) : |x| ≤ |x+y+z|+|y|+|z| := by
  calc
    |x| = |x+y+z-y-z| := by congr 1; ring
    _ ≤ |x+y+z-y|+|z| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le _ (-z)
    _ ≤ |x+y+z|+|y|+|z| := by
      apply add_le_add_left
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (x+y+z) (-y)

/-- A displacement at the chosen stride keeps the total difference well
away from zero after the allowed error in the projected centers. -/
theorem stride_gap {p m S : ℕ} (hp : 16*S ≤ p) (hS : 1000 ≤ S) (hm : 0 < m)
    (f g : ℤ) (hf : 4*|f| ≤ (p : ℤ)*m ∨ 32*(p : ℤ)*m ≤ |f|)
    (hg : |g| ≤ 400*(m : ℤ)) (d : ℤ) (hd : (p : ℤ)*m ≤ |d|)
    (hd' : |d| ≤ 10*(p : ℤ)*m) :
    4*(S : ℤ)*m ≤ |f+d+g| := by
  have hm' : (0 : ℤ) ≤ m := by exact_mod_cast hm.le
  have hp' : (16 : ℤ)*S ≤ p := by exact_mod_cast hp
  have hS' : (1000 : ℤ) ≤ S := by exact_mod_cast hS
  have hpM := mul_le_mul_of_nonneg_right hp' hm'
  have hSM := mul_le_mul_of_nonneg_right hS' hm'
  rcases hf with hf | hf
  · have htri : |d| ≤ |f+d+g|+|f|+|g| := by
      simpa only [add_comm d f] using abs_term_le d f g
    nlinarith only [htri,hpM,hSM,hf,hg,hd]
  · have htri := abs_term_le f d g
    nlinarith only [htri,hpM,hSM,hf,hg,hd']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
