module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Correlation
import Mathlib.Tactic

/-! The transverse site mirror, paired with the existing transverse
bond mirror. Both act on a finite time circle of arbitrary length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open FixedCenter.Large.Spectrum
open FixedCenter.Large (prismMap)

/-- The site version of the transverse reflection. As in the time
mirror, bonds lying in a fixed layer have half weight on each side. -/
def siteMirror (n m : ℕ) : Mirror (prismMap n (len m)) 1 where
  map t := (t.1,-t.2.1,t.2.2)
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
    · simp [sub_eq_add_neg,add_comm]
    · simp
  half := {t | t.2.1.val ≤ m+1}
  cover t := by
    have h := val_opposite t.2.1
    have hx := val_lt t.2.1
    change t.2.1.val ≤ m+1 ∨ (-t.2.1).val ≤ m+1
    split_ifs at h <;> omega
  fixed t h1 h2 := by
    have h := val_opposite t.2.1
    have hx := val_lt t.2.1
    change t.2.1.val ≤ m+1 at h1
    change (-t.2.1).val ≤ m+1 at h2
    refine Prod.ext rfl (Prod.ext (ZMod.val_injective _ ?_) rfl)
    change (-t.2.1).val = t.2.1.val
    split_ifs at h <;> omega
  share t i :=
    if i = 1 then (if t.2.1.val ≤ m then 1 else 0)
    else if t.2.1.val = 0 ∨ t.2.1.val = m+1 then 1/2 else if t.2.1.val ≤ m then 1 else 0
  inside t i h := by
    have hs := val_succ t.2.1
    have hx := val_lt t.2.1
    change t.2.1.val ≤ m+1 ∧ _
    obtain rfl | rfl | rfl : i = 1 ∨ i = 0 ∨ i = 2 := by omega
    · have h0 : t.2.1.val ≤ m := by
        by_contra h'
        exact h (by simp [h'])
      refine ⟨by omega,?_⟩
      rw [step_one]
      change (t.2.1 + 1).val ≤ m+1
      split_ifs at hs <;> omega
    all_goals
      have h0 : t.2.1.val ≤ m+1 := by
        by_contra h'
        exact h (by
          rw [ite_eq_right (by decide),ite_eq_right (by omega),ite_eq_right (by omega)])
      refine ⟨h0,?_⟩
      first | rw [step_zero] | rw [step_two]
      change (t.2.1 + 0).val ≤ m+1
      rwa [add_zero]
  lateral_share t i hi := by
    have h := val_opposite t.2.1
    have hx := val_lt t.2.1
    simp only [ite_eq_right hi]
    split_ifs at h ⊢ <;> first | omega | norm_num
  normal_share t _ := by
    have h := val_opposite_pred t.2.1
    have hx := val_lt t.2.1
    rw [step_one]
    change (if (1:Fin 3) = 1 then (if t.2.1.val ≤ m then (1:ℝ) else 0) else _) +
      (if (1:Fin 3) = 1 then (if (-t.2.1 - 1).val ≤ m then (1:ℝ) else 0) else _) = 1
    simp only [ite_true]
    split_ifs <;> first | omega | norm_num
  joined_share t h := by
    exfalso
    rw [step_one] at h
    have h1 := congrArg (fun z => z.2.1.val) h
    change (t.2.1+1).val = (-t.2.1).val at h1
    have hx := val_lt t.2.1
    rw [val_succ,val_opposite] at h1
    split_ifs at h1 <;> omega

theorem reflection (n : ℕ) {M : ℕ} (hM : Even M) (hpos : 0 < M) {q : ℕ} (hq : q ≤ 1) :
    ∃ R : Mirror (prismMap n M) 1,
      (∀ t, R.map t = (t.1,-(q : ZMod M) - t.2.1,t.2.2)) ∧
      (∀ t, t ∈ R.half ↔ 2 * t.2.1.val + q ≤ M) := by
  obtain ⟨m,hm⟩ : ∃ m, M = len m := by
    obtain ⟨m,hm⟩ := hM
    exact ⟨m-1,by unfold len; omega⟩
  subst M
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
  · refine ⟨siteMirror n m,fun t => ?_,fun t => ?_⟩
    · simp [siteMirror]
    change t.2.1.val ≤ m+1 ↔ _
    unfold len
    omega
  refine ⟨sideMirror n m,fun t => ?_,fun t => ?_⟩
  · simp [sideMirror]
  change t.2.1.val ≤ m ↔ _
  unfold len
  omega

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
