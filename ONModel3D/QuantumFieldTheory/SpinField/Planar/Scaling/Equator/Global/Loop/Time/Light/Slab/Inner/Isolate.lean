module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Region.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Isolate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Isolating the distinguished time reading in the inner cylinder -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner.Family

open Plate (Pose Event)
open UniqueCFT.Entropy

/-- The distinguished time displacement precedes the seven fixed samples. -/
def positions (a : Fin 7 → ℤ) (j : ℤ) : Chess.Slot → ℤ :=
  (Fin.cons j a : Fin 8 → ℤ) ∘ Chess.slot.symm

@[simp] theorem positions_zero (a : Fin 7 → ℤ) (j : ℤ) : positions a j (Chess.slot 0) = j := by
  simp [positions]

theorem position_inside {m : ℕ} {a : Fin 7 → ℤ} {j : ℤ}
    (ha : Inside m a) (hj : j.natAbs ≤ 100*m) (i : Chess.Slot) :
    (positions a j i).natAbs ≤ 100*m := by
  simp only [positions, Function.comp_apply]
  generalize Chess.slot.symm i = k
  cases k using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hj
  | succ k => simpa only [Fin.cons_succ] using ha k

private theorem positions_other (a : Fin 7 → ℤ) (j : ℤ) {i : Chess.Slot}
    (hi : i ≠ Chess.slot 0) : positions a j i = positions a 0 i := by
  have h : Chess.slot.symm i ≠ 0 := by
    intro he
    apply hi
    rw [← he, Equiv.apply_symm_apply]
  simp only [positions, Function.comp_apply]
  generalize Chess.slot.symm i = k at h ⊢
  cases k using Fin.cases with
  | zero => exact (h rfl).elim
  | succ k => simp only [Fin.cons_succ]

variable {n : ℕ} (F : Family n)

/-- Changing the distinguished sample only moves its own event, preserving
its two transverse placement coordinates. -/
theorem events_position (h : ℕ) (a : Fin 7 → ℤ) (v w j : ℤ) :
    F.events h (positions a j) v w = fun i =>
      if i = Chess.slot 0 then
        (F.events h (positions a 0) v w i).move
          (if F.neg (Chess.slot 0).2 then -2*j else 2*j) 0 0
      else F.events h (positions a 0) v w i := by
  funext i
  by_cases hi : i = Chess.slot 0
  · subst i
    rw [ite_eq_left rfl]
    have hz : ![(0 : ℤ), 0] = (0 : Sweep.Site) := by
      funext k
      fin_cases k <;> rfl
    have hx : (Chess.slot 0).2.1 = 1 := by rw [Chess.slot_zero]
    have hy : (Chess.slot 0).1 = 1 := by rw [Chess.slot_zero]
    simp only [events, Plate.east, Plate.north, xs, ys, Finset.mem_filter, Finset.mem_univ,
      true_and, hx, hy, ite_true, positions_zero]
    simp [event, start, Event.move, Pose.move, hz, add_assoc, add_left_comm, add_comm]
  · rw [ite_eq_right hi]
    simp only [events, Plate.east, Plate.north, positions_other a j hi]

variable {F} {T d : ℕ+} {h D E R q₁ q₂ S m : ℕ} {τ : ℤ}

/-- A stride chosen from the base event times isolates the distinguished
sample after both tilted displacements, uniformly in the other seven offsets. -/
theorem Fits.isolate (hf : F.Fits T d h D E R τ) (geo : Geometry T d h D E q₁ q₂ R)
    (hs : 1000 ≤ S) (hm : 0 < m)
    (hsmall : ∀ p : ℕ, 16*S ≤ p → p ≤ 256^16*(16*S) → 20*p*m ≤ R) :
    ∃ p : ℕ, 16*S ≤ p ∧ p ≤ 256^16*(16*S) ∧
      ∀ a, Inside m a → ∀ k l : ℕ, m ≤ k → k ≤ 2*m → m ≤ l → l ≤ 2*m →
        ∀ i : Chess.Slot, i ≠ Chess.slot 0 →
          let Z := F.events h (positions a 0) ((p : ℤ)*k) (4*(p : ℤ)*l)
          2*((S*m : ℕ) : ℤ) ≤ |(Z i).time-(Z (Chess.slot 0)).time| ∧
            |(Z i).time-(Z (Chess.slot 0)).time|+2*((S*m : ℕ) : ℤ) ≤ T.val := by
  let i₀ := Chess.slot 0
  let t (i : Chess.Slot) := F.time i.2
  let U (i : Chess.Slot) := decide (i.2.1 = 1)
  let V (i : Chess.Slot) := decide (i.1 = 1)
  have hUi : U i₀ = true := by simp [U,i₀,Chess.slot_zero]
  have hVi : V i₀ = true := by simp [V,i₀,Chess.slot_zero]
  have hT : 32*R ≤ T.val := by
    have hx := geo.x_room
    have hx' := geo.x_margin
    have hw := geo.width_le
    omega
  have hcenter (i : Chess.Slot) :
      |t i-(τ+((T.val : ℤ)/2)*(i.2.2.val : ℤ))| ≤ (R : ℤ) := by
    have hi := hf.time i.2
    change |t i-(τ+((T.val/2 : ℕ) : ℤ)*(i.2.2.val : ℤ))| ≤ (R : ℤ) at hi
    have hc : ((T.val/2 : ℕ) : ℤ) = (T.val : ℤ)/2 := by omega
    rwa [hc] at hi
  have hi₀ : i₀.2.2.val = 1 := by
    change (Chess.slot 0).2.2.val = 1
    rw [Chess.slot_zero]
    decide
  have hn : Fintype.card Chess.Slot ≤ 16 := by simp [Chess.Slot, ZMod.card]
  have hnear (j : Chess.Slot) (_hj : j ≠ i₀) : |t j-t i₀| ≤ (T.val : ℤ)/2+4*R := by
    have hc₀ := abs_le.mp (hcenter i₀)
    have hcj := abs_le.mp (hcenter j)
    rw [hi₀, Nat.cast_one, mul_one] at hc₀
    have hval : j.2.2.val = 0 ∨ j.2.2.val = 1 := by
      have := j.2.2.val_lt
      omega
    rw [abs_le]
    rcases hval with hval | hval
    · rw [hval, Nat.cast_zero, mul_zero, add_zero] at hcj
      omega
    · rw [hval, Nat.cast_one, mul_one] at hcj
      omega
  have hfar (j : Chess.Slot) (hj : j ≠ i₀) (hx : U j = true) (hy : V j = true) :
      (T.val : ℤ)/2-4*R ≤ |t j-t i₀| := by
    have hx' : j.2.1 = 1 := of_decide_eq_true hx
    have hy' : j.1 = 1 := of_decide_eq_true hy
    have hne : j.2.2 ≠ 1 := by
      intro he
      apply hj
      change j = Chess.slot 0
      rw [Chess.slot_zero]
      exact Prod.ext hy' (Prod.ext hx' he)
    have hval : j.2.2.val = 0 := by
      have hlt := j.2.2.val_lt
      have h' : j.2.2.val ≠ 1 := by
        intro he
        have hjv := ZMod.natCast_zmod_val j.2.2
        rw [he, Nat.cast_one] at hjv
        exact hne hjv.symm
      omega
    have hc₀ := abs_le.mp (hcenter i₀)
    have hcj := abs_le.mp (hcenter j)
    rw [hi₀, Nat.cast_one, mul_one] at hc₀
    rw [hval, Nat.cast_zero, mul_zero, add_zero] at hcj
    have hneg := neg_le_abs (t j-t i₀)
    omega
  obtain ⟨p,hp,hp',he⟩ := Plate.isolate hn i₀ t U V hUi hVi hs hm hT hsmall hnear hfar
  refine ⟨p,hp,hp',fun a ha k l hk hk' hl hl' i hi => ?_⟩
  let g (j : Chess.Slot) := if F.neg j.2 then -2*(positions a 0 j) else 2*(positions a 0 j)
  have hg (j : Chess.Slot) : |g j| ≤ 200*(m : ℤ) := by
    have h := position_inside ha (by simp : (0 : ℤ).natAbs ≤ 100*m) j
    have h' : |positions a 0 j| ≤ 100*(m : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h
    by_cases hj : F.neg j.2 = true <;> norm_num [g,hj,abs_mul] <;> linarith only [h']
  have htime (j : Chess.Slot) :
      (F.events h (positions a 0) ((p : ℤ)*k) (4*(p : ℤ)*l) j).time =
      t j+g j+(if U j then (p : ℤ)*k else 0)+(if V j then 4*(p : ℤ)*l else 0) := by
    simp [events_time, start, t,g,U,V]
  dsimp only
  rw [htime i, htime i₀]
  exact he k l hk hk' hl hl' g hg i hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner.Family
end
