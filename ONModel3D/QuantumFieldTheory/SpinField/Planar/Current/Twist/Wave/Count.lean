module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave.Cube

/-! The period has two pinned slices. Quotient averaging counts them
exactly, independently of the number of periods in the cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave

open StatisticalMechanics Susceptibility NonGaussian Threshold
open PhaseDiagram.Threshold (Cube Side project)
open Profile (projection projection_onto sum_quotient)

variable {L : Side}

theorem left_sum (f : Cube L → ℝ) :
    (∑ e, f ((network L).left e)) = 3 * ∑ x, f x := by
  rw [Fintype.sum_prod_type]
  simp [network,Finset.mul_sum]

theorem right_sum (f : Cube L → ℝ) :
    (∑ e, f ((network L).right e)) = 3 * ∑ x, f x := by
  have h (d : Fin 3) : (∑ x, f ((network L).right (x,d))) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addRight (project L (Pi.single d 1))) f
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp [h]

theorem field_le (s : Cube L → Option Bool) (x : Cube L) :
    Fold.field (network L) s x ≤ 6 * betaChi := by
  let G := network L
  refine (add_le_add (Fold.load_mono G.left (fun e => (Fold.left_bounds G s e).2) x)
    (Fold.load_mono G.right (fun e => (Fold.right_bounds G s e).2) x)).trans_eq ?_
  let f := fun y : Cube L => if y = x then betaChi else 0
  change (∑ e, f ((network L).left e)) + (∑ e, f ((network L).right e)) = _
  rw [left_sum,right_sum]
  simp only [f,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

variable {q : ℕ} [NeZero q] (hd : 2*q ∣ L.val)

def pin (t : ZMod (2*q)) : ℝ := if turn t = none then 1 else 0

theorem pin_sum : ∑ t : ZMod (2*q), pin t = 2 := by
  have hq := NeZero.pos q
  have h₁ : (0 : ZMod (2*q)).val = 0 := ZMod.val_zero
  have h₂ : (q : ZMod (2*q)).val = q := ZMod.val_natCast_of_lt (by omega)
  have h (t : ZMod (2*q)) :
      pin t = (if t = 0 then 1 else 0) + (if t = q then 1 else 0) := by
    have hl : t.val = 0 ↔ t = 0 := by rw [← h₁,(ZMod.val_injective _).eq_iff]
    have hr : t.val = q ↔ t = q :=
      ⟨fun ht => ZMod.val_injective _ (ht.trans h₂.symm),fun ht => ht.symm ▸ h₂⟩
    unfold pin turn
    simp only [side_none]
    by_cases ha : t.val = 0
    · rw [ite_eq_left (Or.inl ha),ite_eq_left (hl.mp ha),ite_eq_right (mt hr.mpr (by omega)),add_zero]
    · simp [ha,mt hl.mpr ha,hr]
  simp_rw [h]
  simp [Finset.sum_add_distrib]
  norm_num

theorem count :
    ∑ x, pin (projection L hd x) = (Fintype.card (Cube L) : ℝ) / q := by
  have h := sum_quotient (projection L hd) (projection_onto L hd) pin
  rw [pin_sum,Nat.cast_mul,Nat.cast_ofNat] at h
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne q))]
  linarith only [h]

theorem loss_le :
    Fold.loss (network L) (state hd) ≤ 6 * betaChi * (Fintype.card (Cube L) / (q:ℝ)) := by
  let f := fun x => pin (projection L hd x)
  have h (e : Cube L × Fin 3) :
      (network L).coupling e - Fold.active (network L) (state hd) e ≤
        betaChi * (f ((network L).left e) + f ((network L).right e)) := by
    have hs (x) : f x = if state hd x = none then 1 else 0 := rfl
    have hβ := betaChi_pos
    rw [hs,hs,Fold.active]
    by_cases hl : state hd ((network L).left e) = none <;>
      by_cases hr : state hd ((network L).right e) = none <;>
      simp [hl,hr,show (network L).coupling e = betaChi from rfl]; linarith only [hβ]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun e _ => h e)).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,left_sum,right_sum,← count hd]
  dsimp only [f]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave
end
