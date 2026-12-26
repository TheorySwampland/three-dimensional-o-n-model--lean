module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Triple

/-! Polarization in the three free coordinates. The six assignments of three
different pairs contribute the same term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark.Triple

open FixedCenter.Large.Radial (Positive)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] (G : Triple N V E)
  {A B D : Reading V N}

theorem form_nonneg (hA : ∀ c, Positive (A c)) (hB : ∀ c, Positive (B c))
    (hD : ∀ c, Positive (D c)) : 0 ≤ G.form A B D :=
  expect_nonneg G.ferro G.nonneg (((hA _).mul (hB _)).mul (hD _))

theorem form_left (A B D F : Reading V N) :
    G.form (A+B) D F = G.form A D F + G.form B D F := by
  simp only [form, Pi.add_apply, add_mul, map_add]

theorem form_middle (A B D F : Reading V N) :
    G.form A (B+D) F = G.form A B F + G.form A D F := by
  simp only [form, Pi.add_apply, mul_add, add_mul, map_add]

theorem form_right (A B D F : Reading V N) :
    G.form A B (D+F) = G.form A B D + G.form A B F := by
  simp only [form, Pi.add_apply, mul_add, map_add]

theorem form_neg_left (A B D : Reading V N) : G.form (-A) B D = -G.form A B D := by
  simp only [form, Pi.neg_apply, neg_mul, map_neg]

theorem form_neg_middle (A B D : Reading V N) : G.form A (-B) D = -G.form A B D := by
  simp only [form, Pi.neg_apply, mul_neg, neg_mul, map_neg]

theorem form_neg_right (A B D : Reading V N) : G.form A B (-D) = -G.form A B D := by
  simp only [form, Pi.neg_apply, mul_neg, map_neg]

theorem cyclic (hA : Equivariant A) (hB : Equivariant B) (hD : Equivariant D) :
    G.form A B D = G.form B D A :=
  (G.swap_left hA hB hD).trans (G.swap_right hB hA hD)

/-- The product of the same reading on all three axes. -/
def cubic (A : Reading V N) := G.form A A A

theorem cubic_add (hA : Equivariant A) (hB : Equivariant B) :
    G.cubic (A+B) = G.cubic A + G.cubic B + 3 * G.form A A B + 3 * G.form B B A := by
  simp only [cubic, form_left, form_middle, form_right]
  rw [G.swap_right hA hB hA, G.cyclic hB hA hA, G.swap_right hB hA hB, G.cyclic hA hB hB]
  ring

theorem cubic_three (hA : Equivariant A) (hB : Equivariant B) (hD : Equivariant D) :
    G.cubic (A+B+D) =
      G.cubic A + G.cubic B + G.cubic D +
      3 * (G.form A A B + G.form A A D + G.form B B A + G.form B B D +
        G.form D D A + G.form D D B) + 6 * G.form A B D := by
  rw [G.cubic_add (hA.add hB) hD, G.cubic_add hA hB, form_left, form_middle, form_middle,
    form_right, G.swap_left hB hA hD]
  ring

theorem cubic_lower (hA : Equivariant A) (hB : Equivariant B) (hD : Equivariant D)
    (ha : ∀ c, Positive (A c)) (hb : ∀ c, Positive (B c)) (hd : ∀ c, Positive (D c)) :
    6 * G.form A B D ≤ G.cubic (A+B+D) := by
  rw [G.cubic_three hA hB hD]
  refine le_add_of_nonneg_left (add_nonneg ?_ (mul_nonneg (by norm_num) ?_))
  · exact add_nonneg (add_nonneg (G.form_nonneg ha ha ha) (G.form_nonneg hb hb hb))
      (G.form_nonneg hd hd hd)
  · exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (G.form_nonneg ha ha hb) (G.form_nonneg ha ha hd)) (G.form_nonneg hb hb ha))
        (G.form_nonneg hb hb hd)) (G.form_nonneg hd hd ha)) (G.form_nonneg hd hd hb)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark.Triple
end
