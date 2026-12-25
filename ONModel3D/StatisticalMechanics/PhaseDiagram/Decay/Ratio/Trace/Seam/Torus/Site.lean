module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Half

/-! The lower half of a dyadic torus under unit steps. A step out of the half across one
of the two bond planes leads to the reflected site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Torus

open StatMech.FrontierA

variable {L : ℕ} {k j : Fin 3} {x : DyadicTorus L}

theorem val_one (L : ℕ) : (1 : ZMod (2 ^ (L + 2))).val = 1 :=
  ZMod.val_one'' (Nat.one_lt_two_pow (by omega)).ne'

theorem val_pred {z : ZMod (2 ^ (L + 2))} (hz : z ≠ 0) : (z - 1).val = z.val - 1 := by
  have h := (ZMod.val_ne_zero z).mpr hz
  rw [ZMod.val_sub (by rw [val_one]; omega), val_one]

theorem val_succ {z : ZMod (2 ^ (L + 2))} (hz : z.val < 2 ^ (L + 1)) :
    (z + 1).val = z.val + 1 := by
  have h : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := pow_succ' 2 (L + 1)
  have h1 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
  rw [ZMod.val_add_of_lt (by rw [val_one]; omega), val_one]

theorem sub_step_apply (x : DyadicTorus L) (i j : Fin 3) :
    (x - isingTorusStep i : DyadicTorus L) j = if j = i then x j - 1 else x j := by
  by_cases h : j = i
  · subst h
    simp [isingTorusStep]
  · simp [isingTorusStep, h]

theorem lower_sub (hx : isingTorusInLowerHalf k x) (hj : x j ≠ 0) :
    isingTorusInLowerHalf k (x - isingTorusStep j) := by
  unfold isingTorusInLowerHalf at hx ⊢
  rw [sub_step_apply]
  split_ifs with h
  · subst h
    rw [val_pred hj]
    omega
  · exact hx

/-- A step inside the planes does not leave the half. -/
theorem lower_add_iff (h : j ≠ k) (x : DyadicTorus L) :
    isingTorusInLowerHalf k (x + isingTorusStep j) ↔ isingTorusInLowerHalf k x := by
  unfold isingTorusInLowerHalf
  rw [Pi.add_apply, isingTorusStep_apply_of_ne j k h.symm, add_zero]

theorem reflect_apply (k : Fin 3) (x : DyadicTorus L) (j : Fin 3) :
    isingTorusReflectSite k x j = if j = k then -x j - 1 else x j := by
  by_cases h : j = k
  · subst h
    rw [ite_eq_left rfl, isingTorusReflectSite_apply_same, isingTorusReflectCoord_eq_neg_sub_one]
  · rw [ite_eq_right h, isingTorusReflectSite_apply_of_ne k j h]

theorem sub_step_eq (hx : isingTorusInLowerHalf k x)
    (h : ¬ isingTorusInLowerHalf k (x - isingTorusStep k)) :
    x - isingTorusStep k = isingTorusReflectSite k x := by
  have hz : x k = 0 := by
    by_contra hz
    exact h (lower_sub hx hz)
  funext j
  rw [sub_step_apply, reflect_apply]
  split_ifs with hj
  · rw [hj, hz, neg_zero]
  · rfl

theorem add_step_eq (hx : isingTorusInLowerHalf k x)
    (h : ¬ isingTorusInLowerHalf k (x + isingTorusStep k)) :
    x + isingTorusStep k = isingTorusReflectSite k x := by
  unfold isingTorusInLowerHalf at hx h
  rw [Pi.add_apply, isingTorusStep_apply_same, val_succ hx] at h
  have hn : (x k).val + 1 + ((x k).val + 1) = 2 ^ (L + 2) := by
    have h : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := pow_succ' 2 (L + 1)
    omega
  have hz : x k + 1 + (x k + 1) = 0 := by
    have := congrArg (Nat.cast : ℕ → ZMod (2 ^ (L + 2))) hn
    rwa [ZMod.natCast_self, Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at this
  funext j
  rw [reflect_apply]
  split_ifs with hj
  · rw [hj, Pi.add_apply, isingTorusStep_apply_same]
    linear_combination hz
  · rw [Pi.add_apply, isingTorusStep_apply_of_ne k j hj, add_zero]

/-- The bonds inside the lower half. -/
abbrev Edge (L : ℕ) (k : Fin 3) := {e : DyadicTorus L × Fin 3 //
  isingTorusInLowerHalf k e.1 ∧ isingTorusInLowerHalf k (e.1 + isingTorusStep e.2)}

def source (e : Edge L k) : Periodic.Half L k := ⟨e.1.1, e.2.1⟩

def target (e : Edge L k) : Periodic.Half L k := ⟨e.1.1 + isingTorusStep e.1.2, e.2.2⟩

/-- The number of planes next to a site. -/
def crossing (k : Fin 3) (x : DyadicTorus L) : NNReal :=
  (if isingTorusInLowerHalf k (x + isingTorusStep k) then 0 else 1) +
    if isingTorusInLowerHalf k (x - isingTorusStep k) then 0 else 1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Torus
end
