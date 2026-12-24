module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Compare

/-! Inserting an excursion across an edge at the first visit of a site increases
the weight of all walks with given numbers of steps by at least the square of
the strength, uniform-phase-diagram/arm/diagonal.md, lines 108–126. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open MvPolynomial

variable {V : Type} [Fintype V] [DecidableEq V] {B : V → V → ℝ} {g : V}

theorem coeff_walk_succ (n : ℕ) (x : V) (t : V × V →₀ ℕ) :
    (walk B g (n + 1) x).coeff t = ∑ y, B x y *
      if (x, y) ∈ t.support then (walk B g n y).coeff (t - Finsupp.single (x, y) 1) else 0 := by
  rw [walk, coeff_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [coeff_C_mul, coeff_X_mul']

theorem coeff_walk_nonneg (hB : Coupling B) (n : ℕ) :
    ∀ (x : V) (t : V × V →₀ ℕ), 0 ≤ (walk B g n x).coeff t := by
  induction n with
  | zero =>
    intro x t
    rw [walk]
    split_ifs
    · rw [coeff_one]
      split_ifs <;> norm_num
    · exact le_rfl
  | succ n ih =>
    intro x t
    rw [coeff_walk_succ]
    refine Finset.sum_nonneg fun y _ => mul_nonneg (hB.nonneg x y) ?_
    split_ifs
    · exact ih y _
    · exact le_rfl

/-- One more step at the beginning. -/
theorem coeff_walk_step (hB : Coupling B) (n : ℕ) (x y : V) (t : V × V →₀ ℕ) :
    B x y * (walk B g n y).coeff t ≤
      (walk B g (n + 1) x).coeff (Finsupp.single (x, y) 1 + t) := by
  rw [coeff_walk_succ]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun z => B x z *
    if (x, z) ∈ (Finsupp.single (x, y) 1 + t).support then
      (walk B g n z).coeff (Finsupp.single (x, y) 1 + t - Finsupp.single (x, z) 1) else 0)
    (fun z _ => mul_nonneg (hB.nonneg x z) ?_) (Finset.mem_univ y))
  · have h : (x, y) ∈ (Finsupp.single (x, y) 1 + t).support := by simp
    rw [ite_eq_left h, add_tsub_cancel_left]
  · split_ifs
    · exact coeff_walk_nonneg hB n z _
    · exact le_rfl

/-- An excursion from `i` to `y` and back as numbers of steps. -/
def trip (i y : V) : V × V →₀ ℕ := Finsupp.single (i, y) 1 + Finsupp.single (y, i) 1

/-- Insert one excursion at a site which is visited. -/
theorem coeff_walk_trip (hB : Coupling B) {i : V} (hi : i ≠ g) (y : V) (n : ℕ) :
    ∀ (x : V) (t : V × V →₀ ℕ), 1 ≤ leave t i →
      B i y * B y i * (walk B g n x).coeff t ≤ (walk B g (n + 2) x).coeff (trip i y + t) := by
  have h0 (n : ℕ) (t : V × V →₀ ℕ) :
      B i y * B y i * (walk B g n i).coeff t ≤ (walk B g (n + 2) i).coeff (trip i y + t) := by
    rw [trip, add_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (coeff_walk_step hB n y i t) (hB.nonneg i y)).trans
      (coeff_walk_step hB (n + 1) i y _)
  induction n with
  | zero =>
    intro x t ht
    have h1 : (walk B g 0 x).coeff t = 0 := by
      rw [walk]
      split_ifs
      · rw [coeff_one, ite_eq_right]
        rintro rfl
        simp [leave] at ht
      · rfl
    rw [h1, mul_zero]
    exact coeff_walk_nonneg hB _ _ _
  | succ n ih =>
    intro x t ht
    by_cases hx : x = i
    · subst hx
      exact h0 (n + 1) t
    rw [coeff_walk_succ, coeff_walk_succ, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hB.nonneg x z)
    by_cases hz : (x, z) ∈ t.support
    · have h1 : (x, z) ∈ (trip i y + t).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply]
        have := Finsupp.mem_support_iff.mp hz
        omega
      have h2 : Finsupp.single (x, z) 1 ≤ t := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hz)
      rw [ite_eq_left hz, ite_eq_left h1, add_tsub_assoc_of_le h2]
      refine ih z _ ?_
      have h3 : leave (t - Finsupp.single (x, z) 1 : V × V →₀ ℕ) i = leave t i := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (fun h => hx (Prod.ext_iff.mp h).1.symm),
          Nat.sub_zero]
      rwa [h3]
    · rw [ite_eq_right hz, mul_zero]
      split_ifs
      · exact coeff_walk_nonneg hB _ _ _
      · exact le_rfl

/-- One excursion to every site of a set. -/
def trips (i : V) (Y : Finset V) : V × V →₀ ℕ := ∑ y ∈ Y, trip i y

theorem coeff_walk_trips (hB : Coupling B) {i : V} (hi : i ≠ g) (Y : Finset V) (n : ℕ) (x : V)
    (t : V × V →₀ ℕ) (ht : 1 ≤ leave t i) :
    (∏ y ∈ Y, B i y * B y i) * (walk B g n x).coeff t ≤
      (walk B g (n + 2 * Y.card) x).coeff (trips i Y + t) := by
  induction Y using Finset.induction_on with
  | empty => simp [trips]
  | insert y Y hy ih =>
    have h1 : 1 ≤ leave (trips i Y + t : V × V →₀ ℕ) i := by
      refine ht.trans (Finset.sum_le_sum fun w _ => ?_)
      rw [Finsupp.add_apply]
      exact Nat.le_add_left _ _
    have h2 := coeff_walk_trip hB hi y (n + 2 * Y.card) x _ h1
    rw [Finset.prod_insert hy, Finset.card_insert_of_notMem hy, trips, Finset.sum_insert hy,
      mul_assoc, add_assoc, mul_add, mul_one, ← add_assoc n]
    exact (mul_le_mul_of_nonneg_left ih (mul_nonneg (hB.nonneg _ _) (hB.nonneg _ _))).trans h2

/-- The excursions to all neighbours use each directed edge at the site once. -/
theorem trips_near (hB : Coupling B) (i : V) :
    ⇑(trips i (near B g i)) = mark (ring B g i) := by
  have hi := self_not_near (g := g) hB i
  funext p
  obtain ⟨a, b⟩ := p
  rw [trips, Finsupp.finsetSum_apply]
  simp only [trip, Finsupp.add_apply, Finsupp.single_apply, Finset.sum_add_distrib, mark, mem_ring,
    Prod.mk.injEq]
  by_cases ha : a = i
  · subst ha
    by_cases hb : b ∈ near B g a
    · have hab : b ≠ a := fun h => hi (h ▸ hb)
      simp [hb, hi, hab.symm, Finset.sum_ite_eq']
    · have h1 : ∀ y ∈ near B g a, y ≠ a := fun y hy h => hi (h ▸ hy)
      simp [hb, hi, Finset.sum_ite_eq']
      intro y hy h
      exact absurd h (h1 y hy)
  · by_cases hb : b = i
    · subst hb
      by_cases hc : a ∈ near B g b
      · simp [ha, hc, Ne.symm ha]
      · simp [ha, hc, Ne.symm ha]
    · simp [ha, hb, Ne.symm ha, Ne.symm hb]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
