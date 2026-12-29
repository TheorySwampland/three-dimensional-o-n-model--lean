module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Isolate.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Isolate
import Mathlib.Tactic.Ring

/-! # Isolating the distinguished ordinary time sample in the reflected band -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band

open UniqueCFT.Entropy
open Inner.Family (positions position_inside)

theorem main_target (j : Fin 2) : main j (Chess.slot 0, false) = true := by
  rw [Chess.slot_zero]
  exact (by decide : ∀ k : Fin 2, main k ((1,1,1),false) = true) j

theorem cross_target (j : Fin 2) : cross j (Chess.slot 0, false) = true := by
  rw [Chess.slot_zero]
  exact (by decide : ∀ k : Fin 2, cross k ((1,1,1),false) = true) j

/-- The distinguished sample is the unique mark moved by both displacements. -/
theorem main_cross {j : Fin 2} {i : Mark} (hm : main j i = true) (hc : cross j i = true) :
    i = (Chess.slot 0, false) := by
  rw [Chess.slot_zero]
  exact (by decide : ∀ (k : Fin 2) (q : Mark),
    main k q = true → cross k q = true → q = ((1,1,1),false)) j i hm hc

private theorem positions_other (b : Fin 7 → ℤ) (k : ℤ) {i : Chess.Slot}
    (hi : i ≠ Chess.slot 0) : positions b k i = positions b 0 i := by
  have h : Chess.slot.symm i ≠ 0 := by
    intro he
    apply hi
    rw [← he, Equiv.apply_symm_apply]
  simp only [positions, Function.comp_apply]
  generalize Chess.slot.symm i = l at h ⊢
  cases l using Fin.cases with
  | zero => exact (h rfl).elim
  | succ l => simp only [Fin.cons_succ]

namespace Marks

variable {n : ℕ} (M : Marks n)

/-- Changing the zeroth sample moves just the distinguished mark in ordinary time. -/
theorem events_position (L : ℕ) (a : Sweep.Site) (j : Fin 2) (b : Fin 7 → ℤ) (v w k : ℤ) :
    M.events L a j (positions b k) v w = fun i =>
      if i = (Chess.slot 0, false) then
        (M.events L a j (positions b 0) v w i).move (-2*k) 0 0
      else M.events L a j (positions b 0) v w i := by
  funext i
  by_cases hi : i = (Chess.slot 0, false)
  · subst i
    rw [ite_eq_left rfl]
    have hz : ![(0 : ℤ), 0] = (0 : Sweep.Site) := by
      funext l
      fin_cases l <;> rfl
    have ht : (Chess.slot 0).2.2 ≠ 0 := by rw [Chess.slot_zero]; decide
    simp [events, shifted, event, markerTime, Plate.Event.move, Plate.Pose.move, hz, ht]
    ring
  · rw [ite_eq_right hi]
    have ht : markerTime L (positions b k) i = markerTime L (positions b 0) i := by
      by_cases hc : i.2 = true
      · simp [markerTime, hc]
      · have h : i.1 ≠ Chess.slot 0 := fun e => hi (Prod.ext e (Bool.eq_false_of_not_eq_true hc))
        simp [markerTime, hc, positions_other b k h]
    simp only [events, shifted, event, ht]

/-- The two angled displacements leave the distinguished ordinary time
cut separated from every other cut, uniformly in the remaining samples. -/
theorem isolate {L R r S m : ℕ} (a : Sweep.Site) (j : Fin 2)
    (hR : 2 ≤ R) (hL : 64*R ≤ L) (hr : r ≤ R) (hs : 1000 ≤ S) (hm : 0 < m)
    (hsmall : ∀ p : ℕ, 16*S ≤ p → p ≤ 256^16*(16*S) → 20*p*m ≤ r) :
    ∃ p : ℕ, 16*S ≤ p ∧ p ≤ 256^16*(16*S) ∧
      ∀ b, Inside m b → ∀ k l : ℕ, m ≤ k → k ≤ 2*m → m ≤ l → l ≤ 2*m →
        ∀ i : Mark, i ≠ (Chess.slot 0, false) →
          let E := M.events L a j (positions b 0) ((p : ℤ)*k) (4*(p : ℤ)*l)
          let d := (E i).time-(E (Chess.slot 0, false)).time
          2*((S*m : ℕ) : ℤ) ≤ |d| ∧ |d|+2*((S*m : ℕ) : ℤ) ≤ (markerPeriod L).val := by
  let i₀ : Mark := (Chess.slot 0, false)
  let t : Mark → ℤ := markerTime L (fun _ => 0)
  have hn : Fintype.card Mark ≤ 16 := by simp [Mark, Chess.Slot, ZMod.card]
  have hT : 32*r ≤ 8*L := by omega
  have hpos : 0 < L := by omega
  have ht₀ : i₀.1.2.2 ≠ 0 := by
    change (Chess.slot 0).2.2 ≠ 0
    rw [Chess.slot_zero]
    decide
  have hnear (i : Mark) (_hi : i ≠ i₀) : |t i-t i₀| ≤ ((8*L:ℕ):ℤ)/2+4*r := by
    have h (i : Mark) : t i = if i.1.2.2 = 0 then 2*(L:ℤ)-1 else 6*(L:ℤ)-1 := by
      unfold t markerTime
      split <;> split <;> ring
    rw [h i, h i₀, ite_eq_right ht₀]
    split <;> rw [abs_le] <;> omega
  obtain ⟨p,hp,hp',he⟩ := Plate.isolate hn i₀ t (main j) (cross j)
    (main_target j) (cross_target j) hs hm hT hsmall hnear
    (fun i hi h₁ h₂ => (hi (main_cross h₁ h₂)).elim)
  refine ⟨p,hp,hp',fun b hb k l hk hk' hl hl' i hi => ?_⟩
  let u : Chess.Slot → ℤ := positions b 0
  let g (i : Mark) : ℤ :=
    let z := if i.2 then 0 else u i.1
    if i.1.2.2 = 0 then 2*z else -2*z
  have hg (i : Mark) : |g i| ≤ 200*(m:ℤ) := by
    have hu : |u i.1| ≤ 100*(m:ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast position_inside hb (by simp : (0 : ℤ).natAbs ≤ 100*m) i.1
    by_cases hrt : i.1.2.2 = 0 <;> cases h : i.2 <;> norm_num [g, h, hrt, abs_mul] <;> omega
  have ht (i : Mark) :
      (M.events L a j u ((p:ℤ)*k) (4*(p:ℤ)*l) i).time =
        t i+g i+(if main j i then (p:ℤ)*k else 0)+(if cross j i then 4*(p:ℤ)*l else 0) := by
    rw [events_time]
    by_cases hrt : i.1.2.2 = 0 <;> cases h : i.2 <;>
      simp [t, g, dt, markerTime, hrt, h, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  change let E := M.events L a j u ((p:ℤ)*k) (4*(p:ℤ)*l)
    2*((S*m : ℕ) : ℤ) ≤ |(E i).time-(E i₀).time| ∧
      |(E i).time-(E i₀).time|+2*((S*m : ℕ) : ℤ) ≤ (markerPeriod L).val
  dsimp only
  rw [markerPeriod_val hpos, ht i, ht i₀]
  exact he k l hk hk' hl hl' g hg i hi

end Marks
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band
end
