module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Separation

/-! Site reflections in the dyadic cubic torus. In a chosen direction
the fixed layers are zero and half the period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable (k : ℕ) (i : Fin 3)

def axisSign (j : Fin 3) : ℤ := if j = i then -1 else 1

theorem axisSign_unit (j : Fin 3) : axisSign i j = 1 ∨ axisSign i j = -1 := by
  unfold axisSign
  split <;> simp

def axisFlip : DyadicTorus k ≃+ DyadicTorus k :=
  dyadicReindex k (Equiv.refl _) (axisSign i) (axisSign_unit i)

theorem axisFlip_apply (x : DyadicTorus k) (j : Fin 3) :
    axisFlip k i x j = if j = i then -x j else x j := by
  by_cases h : j = i <;> simp [axisFlip, dyadicReindex, axisSign, h]

theorem axisFlip_twice : Function.Involutive (axisFlip k i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [axisFlip_apply, h]

def axisSide : Set (DyadicTorus k) :=
  {x | 0 < (x i).val ∧ (x i).val < 2 ^ (k + 1)}

theorem axisFlip_mem (x : DyadicTorus k) :
    axisFlip k i x ∈ axisSide k i ↔ 2 ^ (k + 1) < (x i).val := by
  have hn : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := pow_succ 2 (k+1)
  have hx := (x i).val_lt
  change 0 < (axisFlip k i x i).val ∧ (axisFlip k i x i).val < _ ↔ _
  rw [axisFlip_apply, ite_eq_left rfl, ZMod.neg_val]
  split
  · next h => simp [h]
  · omega

def axisMirror : Mirror (DyadicTorus k) where
  flip := axisFlip k i
  twice := axisFlip_twice k i
  side := axisSide k i
  disjoint x hx := mt (axisFlip_mem k i x).mp (not_lt_of_ge hx.2.le)
  fixed x hx hy := by
    have hn : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := pow_succ 2 (k+1)
    rw [axisFlip_mem] at hy
    change ¬(0 < (x i).val ∧ (x i).val < 2 ^ (k+1)) at hx
    funext j
    rw [axisFlip_apply]
    split
    · next h =>
        subst j
        apply ZMod.val_injective
        rw [ZMod.neg_val]
        split
        · next h => simp [h]
        · next h => have := ZMod.val_pos.mpr h; omega
    · rfl

/-- The wraparound bond ends on the zero layer. All other bonds change
the integer representative of the chosen coordinate by at most one. -/
theorem axis_sameHalf (x : DyadicTorus k) (j : Fin 3) :
    (axisMirror k i).SameHalf x (x + dyadicProjection k (Pi.single j 1)) := by
  rw [dyadicProjection_step]
  simp only [Mirror.SameHalf, axisMirror, axisFlip_mem]
  let u : DyadicTorus k := Pi.single j 1
  have hn : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := pow_succ 2 (k+1)
  have hu : (u i).val ≤ 1 := by
    by_cases h : i = j
    · simp only [u, h, Pi.single_eq_same, ZMod.val_one_eq_one_mod]
      exact Nat.mod_le _ _
    · simp [u, h]
  have hx := (x i).val_lt
  change (¬2 ^ (k+1) < (x i).val) ∧ (¬2 ^ (k+1) < (x i + u i).val) ∨
    (¬(0 < (x i).val ∧ (x i).val < 2 ^ (k+1))) ∧
    (¬(0 < (x i + u i).val ∧ (x i + u i).val < 2 ^ (k+1)))
  rcases lt_or_ge ((x i).val + (u i).val) (2^(k+2)) with h | h
  · rw [ZMod.val_add_of_lt h]
    omega
  · rw [ZMod.val_add_of_le h]
    omega

theorem axis_splits (N : ℕ+) :
    (axisMirror k i).Splits (torusEnergy (N := N) (dyadicProjection k)) := by
  apply Mirror.splits_torusEnergy _ _ (axis_sameHalf k i)
  intro ω
  have hb : PreservesBonds (dyadicProjection k) (axisFlip k i) (Equiv.refl _) :=
    preservesBonds_dyadic k (Equiv.refl _) (axisSign i) (axisSign_unit i)
  simpa only [zero_add, Function.comp_def, axisMirror] using
    torusEnergy_affine (dyadicProjection k) (axisFlip k i) (Equiv.refl _) hb 0 ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
