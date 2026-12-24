module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Coordinate

/-! The two coordinate foldings of the constant table on the periodic prism,
continuity/fold-spectrum.md, sections 1 and 3, and
uniform-phase-diagram/center/frequency.md, section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold

open MeasureTheory LeeYang PhaseDiagram

theorem finEquiv_add_one (M : ℕ) [NeZero M] (k : Fin M) :
    ZMod.finEquiv M (k + 1) = ZMod.finEquiv M k + 1 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  rfl

theorem val_finEquiv (M : ℕ) [NeZero M] (k : Fin M) : (ZMod.finEquiv M k).val = k := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  rfl

theorem prismMap_zero (n M : ℕ) : prismMap n M (Pi.single 0 1) = (1, 0, 0) := by
  simp [prismMap]

theorem prismMap_one (n M : ℕ) : prismMap n M (Pi.single 1 1) = (0, 1, 0) := by
  simp [prismMap]

theorem prismMap_two (n M : ℕ) : prismMap n M (Pi.single 2 1) = (0, 0, 1) := by
  simp [prismMap]

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The layers orthogonal to the second direction. -/
def secondChart (n M : ℕ) [NeZero M] :
    Fin M × (ZMod n × ZMod M) ≃ ZMod n × ZMod M × ZMod M where
  toFun x := (x.2.1, ZMod.finEquiv M x.1, x.2.2)
  invFun x := ((ZMod.finEquiv M).symm x.2.1, (x.1, x.2.2))
  left_inv x := by simp
  right_inv x := by simp

/-- The layers orthogonal to the third direction. -/
def thirdChart (n M : ℕ) [NeZero M] :
    Fin M × (ZMod n × ZMod M) ≃ ZMod n × ZMod M × ZMod M where
  toFun x := (x.2.1, x.2.2, ZMod.finEquiv M x.1)
  invFun x := ((ZMod.finEquiv M).symm x.2.2, (x.1, x.2.1))
  left_inv x := by simp
  right_inv x := by simp

/-- The time table with a square wave in the second direction. -/
def secondTable (L : ℕ) (t : ℝ) (e : (ZMod n × ZMod M × ZMod M) × Fin 3) : ℝ :=
  if e.2 = 0 then square L (e.1.2.1.val : ℤ) * t else 0

/-- The time table with square waves in both transverse directions. -/
def crossTable (L L' : ℕ) (t : ℝ) (e : (ZMod n × ZMod M × ZMod M) × Fin 3) : ℝ :=
  if e.2 = 0 then square L' (e.1.2.2.val : ℤ) * (square L (e.1.2.1.val : ℤ) * t) else 0

variable {N : ℕ+} {β : ℝ} (i j : Fin N)

theorem norm_uniform_le (hβ : 0 ≤ β) {L : ℕ} (hL : 2 * L ∣ M) (t : ℝ) :
    ‖twisted β (prismMap n M) i j (fun e => t * uniform e)‖ ≤
      (twisted β (prismMap n M) i j (secondTable L t)).re := by
  obtain ⟨m, hm⟩ := hL
  have hM : M = 2 * m * L := by rw [hm]; ring
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => NeZero.ne M (by rw [hm, h, mul_zero])
  subst hM
  refine norm_twisted_le i j hβ (prismMap n _) 1 hm0 (secondChart n _)
    (fun k b => if k = 0 then (b.1 + 1, b.2) else (b.1, b.2 + 1)) ?_ ?_
    (fun _ k => if k = 0 then t else 0) ?_ ?_
  · intro k b
    simp [secondChart, prismMap_one, finEquiv_add_one]
  · intro k b d hd
    match d with
    | 0 => simp [secondChart, prismMap_zero]
    | 1 => exact absurd rfl hd
    | 2 => simp [secondChart, prismMap_two]
  · intro k b d
    match d with
    | 0 => simp [uniform]
    | 1 => simp [uniform]
    | 2 => simp [uniform]
  · intro k b d
    match d with
    | 0 => simp [secondTable, secondChart, val_finEquiv]
    | 1 => simp [secondTable]
    | 2 => simp [secondTable]

theorem norm_second_le (hβ : 0 ≤ β) (L : ℕ) {L' : ℕ} (hL : 2 * L' ∣ M) (t : ℝ) :
    ‖twisted β (prismMap n M) i j (secondTable L t)‖ ≤
      (twisted β (prismMap n M) i j (crossTable L L' t)).re := by
  obtain ⟨m, hm⟩ := hL
  have hM : M = 2 * m * L' := by rw [hm]; ring
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => NeZero.ne M (by rw [hm, h, mul_zero])
  subst hM
  refine norm_twisted_le i j hβ (prismMap n _) 2 hm0 (thirdChart n _)
    (fun k b => if k = 0 then (b.1 + 1, b.2) else (b.1, b.2 + 1)) ?_ ?_
    (fun b k => if k = 0 then square L (b.2.val : ℤ) * t else 0) ?_ ?_
  · intro k b
    simp [thirdChart, prismMap_two, finEquiv_add_one]
  · intro k b d hd
    match d with
    | 0 => simp [thirdChart, prismMap_zero]
    | 1 => simp [thirdChart, prismMap_one]
    | 2 => exact absurd rfl hd
  · intro k b d
    match d with
    | 0 => simp [secondTable, thirdChart]
    | 1 => simp [secondTable]
    | 2 => simp [secondTable]
  · intro k b d
    match d with
    | 0 => simp [crossTable, thirdChart, val_finEquiv]
    | 1 => simp [crossTable]
    | 2 => simp [crossTable]

/-- Both coordinate foldings. -/
theorem norm_uniform_le_cross (hβ : 0 ≤ β) {L L' : ℕ} (hL : 2 * L ∣ M) (hL' : 2 * L' ∣ M)
    (t : ℝ) : ‖twisted β (prismMap n M) i j (fun e => t * uniform e)‖ ≤
      ‖twisted β (prismMap n M) i j (crossTable L L' t)‖ :=
  ((norm_uniform_le i j hβ hL t).trans (Complex.re_le_norm _)).trans
    ((norm_second_le i j hβ L hL' t).trans (Complex.re_le_norm _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold
