module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Side
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Coefficient

/-! Periodic distances for the spatial and temporal cutoffs in response/slice
and response/gap. The choice of representative at the antipode is immaterial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window

open PhaseDiagram.Threshold

variable {p : ℕ} {L : Side}

abbrev level (x : ZMod p) : ℕ := FixedCenter.Large.Spectrum.level x

@[simp] theorem level_zero : level (0 : ZMod p) = 0 :=
  FixedCenter.Large.Spectrum.level_eq_zero.mpr rfl

@[simp] theorem level_neg (x : ZMod p) : level (-x) = level x :=
  ZMod.natAbs_valMinAbs_neg x

theorem level_sub_comm (x y : ZMod p) : level (x-y) = level (y-x) := by
  rw [← level_neg, neg_sub]

theorem level_add_le (x y : ZMod p) : level (x+y) ≤ level x + level y :=
  (ZMod.natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le _ _)

theorem level_sub_le (x y : ZMod p) : level (x-y) ≤ level x + level y := by
  simpa only [sub_eq_add_neg, level_neg] using level_add_le x (-y)

theorem level_triangle (x y z : ZMod p) : level (x-z) ≤ level (x-y) + level (y-z) := by
  simpa only [sub_add_sub_cancel] using level_add_le (x-y) (y-z)

theorem abs_level_sub_le (x y : ZMod p) :
    |(level x : ℝ) - level y| ≤ level (x-y) := by
  have h1 : level x ≤ level (x-y) + level y := by
    simpa only [sub_add_cancel] using level_add_le (x-y) y
  have h2 : level y ≤ level (x-y) + level x := by
    simpa only [sub_add_cancel, level_sub_comm y x] using level_add_le (y-x) x
  rw [abs_sub_le_iff]
  constructor
  · exact sub_le_iff_le_add.mpr (by exact_mod_cast h1)
  · exact sub_le_iff_le_add.mpr (by exact_mod_cast h2)

theorem level_one (L : Side) : level (1 : ZMod L.val) = 1 := by
  have h : 1 ≤ L.val / 2 := by have := L.property.2; omega
  have h1 := ZMod.valMinAbs_natCast_of_le_half h
  rw [Nat.cast_one] at h1
  change (1 : ZMod L.val).valMinAbs.natAbs = 1
  rw [h1, Int.natAbs_natCast]

theorem level_natCast {k : ℕ} (hk : k ≤ p / 2) : level (k : ZMod p) = k := by
  change (k : ZMod p).valMinAbs.natAbs = k
  rw [ZMod.valMinAbs_natCast_of_le_half hk, Int.natAbs_natCast]

/-- Maximum of the three periodic coordinate distances. -/
def radius (x : Cube L) : ℕ := Finset.univ.sup fun i => level (x i)

theorem level_le_radius (x : Cube L) (i : Fin 3) : level (x i) ≤ radius x :=
  Finset.le_sup (f := fun j => level (x j)) (Finset.mem_univ i)

@[simp] theorem radius_zero : radius (0 : Cube L) = 0 := by
  simp [radius]

@[simp] theorem radius_neg (x : Cube L) : radius (-x) = radius x := by
  simp [radius]

theorem radius_sub_comm (x y : Cube L) : radius (x-y) = radius (y-x) := by
  rw [← radius_neg, neg_sub]

theorem radius_add_le (x y : Cube L) : radius (x+y) ≤ radius x + radius y := by
  refine Finset.sup_le fun i _ => ?_
  exact (level_add_le (x i) (y i)).trans
    (Nat.add_le_add (level_le_radius x i) (level_le_radius y i))

theorem radius_triangle (x y z : Cube L) :
    radius (x-z) ≤ radius (x-y) + radius (y-z) := by
  simpa only [sub_add_sub_cancel] using radius_add_le (x-y) (y-z)

theorem radius_step (L : Side) (i : Fin 3) :
    radius (project L (Pi.single i 1)) = 1 := by
  rw [project_step]
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = i <;> simp [hj, level_one L]
  · simpa only [Pi.single_eq_same, level_one L] using
      level_le_radius (L := L) (Pi.single i 1) i

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window
end
