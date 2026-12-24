module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Reflection
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Root
import Mathlib.Data.ZMod.ValMinAbs

/-! The time reflection through a layer of sites and the transverse
reflection between two layers on the periodic prism,
continuity/pressure-reverse.md, lines 52–60, and infrared/decay.md,
lines 117–135. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

instance (m : ℕ) : NeZero (len m) := ⟨(len_pos m).ne'⟩

variable {m : ℕ}

theorem val_lt (x : ZMod (len m)) : x.val < 2 * (m+1) := ZMod.val_lt x

theorem val_of_eq {x : ZMod (len m)} {k : ℕ} (hk : k < 2 * (m+1)) (h : x = k) : x.val = k := by
  rw [h]
  exact ZMod.val_cast_of_lt hk

theorem val_succ (x : ZMod (len m)) :
    (x + 1).val = if x.val = 2*m+1 then 0 else x.val + 1 := by
  have hx := val_lt x
  split_ifs with h
  · apply val_of_eq (by omega)
    have he : ((2*m+1 : ℕ) : ZMod (len m)) + 1 = ((len m : ℕ) : ZMod (len m)) := by
      rw [← Nat.cast_add_one]
      rfl
    calc x + 1 = ((x.val : ℕ) : ZMod (len m)) + 1 := by rw [ZMod.natCast_zmod_val]
      _ = ((0 : ℕ) : ZMod (len m)) := by rw [h,he,ZMod.natCast_self,Nat.cast_zero]
  · apply val_of_eq (by omega)
    rw [Nat.cast_add_one,ZMod.natCast_zmod_val]

theorem val_mirror (x : ZMod (len m)) : (-1 - x).val = 2*m+1 - x.val := by
  have hx := val_lt x
  apply val_of_eq (by omega)
  have h : ((2*m+1 - x.val : ℕ) : ZMod (len m)) + x + 1 = 0 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [ZMod.val_cast_of_lt (show x.val < len m from ZMod.val_lt x),← Nat.cast_add,
      ← Nat.cast_add_one,Nat.sub_add_cancel (by omega)]
    exact ZMod.natCast_self (len m)
  linear_combination -h

theorem val_mirror_pred (x : ZMod (len m)) :
    (-1 - x - 1).val = if x.val = 2*m+1 then 2*m+1 else 2*m - x.val := by
  have hx := val_lt x
  have h : -1 - x - 1 = -1 - (x+1) := by ring
  rw [h,val_mirror,val_succ]
  split_ifs <;> omega

theorem val_opposite (x : ZMod (len m)) :
    (-x).val = if x.val = 0 then 0 else 2*m+2 - x.val := by
  have hx := val_lt x
  have h : -x = -1 - x + 1 := by ring
  rw [h,val_succ,val_mirror]
  split_ifs <;> omega

theorem val_opposite_pred (x : ZMod (len m)) : (-x - 1).val = 2*m+1 - x.val := by
  have h : -x - 1 = -1 - x := by ring
  rw [h,val_mirror]

theorem step_zero (n M : ℕ) : step (prismMap n M) 0 = (1,0,0) := by
  simp [step,prismMap]

theorem step_one (n M : ℕ) : step (prismMap n M) 1 = (0,1,0) := by
  simp [step,prismMap]

theorem step_two (n M : ℕ) : step (prismMap n M) 2 = (0,0,1) := by
  simp [step,prismMap]

/-- Reflection of time through the layers zero and `m+1`. -/
def timeMirror (m M : ℕ) : Mirror (prismMap (len m) M) 0 where
  map t := (-t.1,t.2)
  involutive t := by simp
  lateral t i hi := by
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · rw [step_one]
      ext <;> simp
    · rw [step_two]
      ext <;> simp
  normal t := by
    rw [step_zero]
    ext
    · simp [sub_eq_add_neg,add_comm]
    · simp
    · simp
  half := {t | t.1.val ≤ m+1}
  cover t := by
    have h := val_opposite t.1
    have hx := val_lt t.1
    change t.1.val ≤ m+1 ∨ (-t.1).val ≤ m+1
    split_ifs at h <;> omega
  fixed t h1 h2 := by
    have h := val_opposite t.1
    have hx := val_lt t.1
    change t.1.val ≤ m+1 at h1
    change (-t.1).val ≤ m+1 at h2
    refine Prod.ext (ZMod.val_injective _ ?_) rfl
    change (-t.1).val = t.1.val
    split_ifs at h <;> omega
  share t i :=
    if i = 0 then (if t.1.val ≤ m then 1 else 0)
    else if t.1.val = 0 ∨ t.1.val = m+1 then 1/2 else if t.1.val ≤ m then 1 else 0
  inside t i h := by
    have hs := val_succ t.1
    have hx := val_lt t.1
    change t.1.val ≤ m+1 ∧ _
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · have h0 : t.1.val ≤ m := by
        by_contra h'
        exact h (by simp [h'])
      refine ⟨by omega,?_⟩
      rw [step_zero]
      change (t.1 + 1).val ≤ m+1
      split_ifs at hs <;> omega
    all_goals
      have h0 : t.1.val ≤ m+1 := by
        by_contra h'
        exact h (by
          rw [ite_eq_right (by decide),ite_eq_right (by omega),ite_eq_right (by omega)])
      refine ⟨h0,?_⟩
      first | rw [step_one] | rw [step_two]
      change (t.1 + 0).val ≤ m+1
      rwa [add_zero]
  lateral_share t i hi := by
    have h := val_opposite t.1
    have hx := val_lt t.1
    simp only [ite_eq_right hi]
    split_ifs at h ⊢ <;> first | omega | norm_num
  normal_share t _ := by
    have h := val_opposite_pred t.1
    have hx := val_lt t.1
    rw [step_zero]
    change (if (0:Fin 3) = 0 then (if t.1.val ≤ m then (1:ℝ) else 0) else _) +
      (if (0:Fin 3) = 0 then (if (-t.1 - 1).val ≤ m then (1:ℝ) else 0) else _) = 1
    simp only [ite_true]
    split_ifs <;> first | omega | norm_num
  joined_share t h := by
    exfalso
    rw [step_zero] at h
    have h1 := congrArg (fun z => (Prod.fst z).val) h
    change (t.1+1).val = (-t.1).val at h1
    have hx := val_lt t.1
    rw [val_succ,val_opposite] at h1
    split_ifs at h1 <;> omega

/-- Reflection of the first transverse coordinate between two layers. -/
def sideMirror (n m : ℕ) : Mirror (prismMap n (len m)) 1 where
  map t := (t.1,-1 - t.2.1,t.2.2)
  involutive t := by simp
  lateral t i hi := by
    obtain rfl | rfl : i = 0 ∨ i = 2 := by omega
    · rw [step_zero]
      ext <;> simp
    · rw [step_two]
      ext <;> simp
  normal t := by
    rw [step_one]
    ext
    · simp
    · simp [sub_eq_add_neg,add_comm,add_left_comm]
    · simp
  half := {t | t.2.1.val ≤ m}
  cover t := by
    have h := val_mirror t.2.1
    have hx := val_lt t.2.1
    change t.2.1.val ≤ m ∨ (-1 - t.2.1).val ≤ m
    omega
  fixed t h1 h2 := by
    have h := val_mirror t.2.1
    have hx := val_lt t.2.1
    change t.2.1.val ≤ m at h1
    change (-1 - t.2.1).val ≤ m at h2
    omega
  share t i :=
    if i = 1 then (if t.2.1.val < m then 1 else 0) else if t.2.1.val ≤ m then 1 else 0
  inside t i h := by
    have hs := val_succ t.2.1
    have hx := val_lt t.2.1
    change t.2.1.val ≤ m ∧ _
    obtain rfl | rfl | rfl : i = 1 ∨ i = 0 ∨ i = 2 := by omega
    · have h0 : t.2.1.val < m := by
        by_contra h'
        exact h (by simp [h'])
      refine ⟨by omega,?_⟩
      rw [step_one]
      change (t.2.1 + 1).val ≤ m
      split_ifs at hs <;> omega
    all_goals
      have h0 : t.2.1.val ≤ m := by
        by_contra h'
        exact h (by rw [ite_eq_right (by decide),ite_eq_right h'])
      refine ⟨h0,?_⟩
      first | rw [step_zero] | rw [step_two]
      change (t.2.1 + 0).val ≤ m
      rwa [add_zero]
  lateral_share t i hi := by
    have h := val_mirror t.2.1
    have hx := val_lt t.2.1
    simp only [ite_eq_right hi]
    split_ifs <;> first | omega | norm_num
  normal_share t ht := by
    have h := val_mirror_pred t.2.1
    have hx := val_lt t.2.1
    have hs := val_succ t.2.1
    have hr := val_mirror t.2.1
    have hne : (t.2.1+1).val ≠ (-1 - t.2.1).val := fun he => ht (by
      rw [step_one]
      exact Prod.ext (add_zero _) (Prod.ext (ZMod.val_injective _ he) (add_zero _)))
    rw [step_one]
    change (if (1:Fin 3) = 1 then (if t.2.1.val < m then (1:ℝ) else 0) else _) +
      (if (1:Fin 3) = 1 then (if (-1 - t.2.1 - 1).val < m then (1:ℝ) else 0) else _) = 1
    simp only [ite_true]
    split_ifs at h hs ⊢ <;> first | omega | norm_num
  joined_share t ht := by
    have h := val_mirror_pred t.2.1
    have hx := val_lt t.2.1
    have hs := val_succ t.2.1
    have hr := val_mirror t.2.1
    rw [step_one] at ht ⊢
    have he := congrArg (fun z => (Prod.snd z).1.val) ht
    change (t.2.1+1).val = (-1 - t.2.1).val at he
    change (if (1:Fin 3) = 1 then (if t.2.1.val < m then (1:ℝ) else 0) else _) +
      (if (1:Fin 3) = 1 then (if (-1 - t.2.1 - 1).val < m then (1:ℝ) else 0) else _) = 0
    simp only [ite_true]
    split_ifs at h hs ⊢ <;> first | omega | norm_num

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
