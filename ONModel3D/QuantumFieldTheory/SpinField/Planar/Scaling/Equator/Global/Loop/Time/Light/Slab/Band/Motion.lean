module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Isolate.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Split

/-! # Realizing both band shifts by the angled translations -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band

open UniqueCFT.Entropy

/-- Move a selected family of marks along one spatial axis and in time. -/
def slide {n : ℕ} (j : Fin 2) (E : Mark → Plate.Event n) (q : Mark → Bool) (v : ℤ) :
    Mark → Plate.Event n :=
  if j = 0 then Plate.east E (Finset.univ.filter fun i => q i) v
  else Plate.north E (Finset.univ.filter fun i => q i) v

private theorem move_zero {n : ℕ} (E : Plate.Event n) : E.move 0 0 0 = E := by
  have h : ![(0:ℤ),0] = (0:Sweep.Site) := by
    funext i
    fin_cases i <;> rfl
  simp [Plate.Event.move, Plate.Pose.move, h]

private theorem move_twice {n : ℕ} (E : Plate.Event n) (a b u v x y : ℤ) :
    (E.move a u v).move b x y = E.move (a+b) (u+x) (v+y) := by
  simp [Plate.Event.move, Plate.Pose.move, add_assoc]

private theorem axis_cases (j : Fin 2) : j = 0 ∨ j = 1 :=
  (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) j

namespace Marks

variable {n : ℕ} (M : Marks n)

theorem events_zero (L : ℕ) (a : Sweep.Site) (j : Fin 2) (u : Chess.Slot → ℤ) :
    M.events L a j u 0 0 = M.event L a u := by
  funext i
  simp [events, shifted, dt, dx, move_zero]

theorem events_main (L : ℕ) (a : Sweep.Site) (j : Fin 2) (u : Chess.Slot → ℤ) (v : ℤ) :
    M.events L a j u v 0 = slide j (M.event L a u) (main j) v := by
  funext i
  rcases axis_cases j with rfl | rfl
  · by_cases h : main 0 i = true <;>
      simp [events, shifted, dt, dx, slide, Plate.east, h, move_zero]
  · by_cases h : main 1 i = true <;>
      simp [events, shifted, dt, dx, slide, Plate.north, h, move_zero]

theorem events_cross (L : ℕ) (a : Sweep.Site) (j : Fin 2) (u : Chess.Slot → ℤ) (v w : ℤ) :
    M.events L a j u v w =
      slide (Equiv.swap 0 1 j) (M.events L a j u v 0) (cross j) w := by
  funext i
  rcases axis_cases j with rfl | rfl
  · by_cases h : cross 0 i = true <;>
      simp [events, shifted, dt, dx, slide, Plate.north, h, move_twice]
  · by_cases h : cross 1 i = true <;>
      simp [events, shifted, dt, dx, slide, Plate.east, h, move_twice]

/-- The two reflected time cells remain disjoint in the periodic time
coordinate after the two bounded shifts and the sample displacement. -/
theorem events_cell {L R : ℕ} {a : Sweep.Site} {j : Fin 2} {u : Chess.Slot → ℤ} {v w : ℤ}
    (hL : 64*R ≤ L) (hr : 2 ≤ R) (hv : |v| ≤ (R:ℤ)) (hw : |w| ≤ (R:ℤ))
    (ht : ∀ i, 2*|u i| ≤ (R:ℤ)) :
    ∀ i i' : Mark, ((M.events L a j u v w i).time : ZMod (markerPeriod L).val) =
      ((M.events L a j u v w i').time : ZMod (markerPeriod L).val) →
      i.1.2.2 = i'.1.2.2 := by
  let t (i : Mark) := (M.events L a j u v w i).time
  have hwindow (i : Mark) :
      (if i.1.2.2 = 0 then 0 else 4*(L:ℤ)) ≤ t i ∧
        t i < (if i.1.2.2 = 0 then 4*(L:ℤ) else 8*(L:ℤ)) := by
    let y := if i.2 then 0 else u i.1
    have hy : 2*|y| ≤ (R:ℤ) := by
      dsimp only [y]
      split
      · simp
      · exact ht i.1
    have hya := neg_le_abs y
    have hyb := le_abs_self y
    have hm : |if main j i then v else 0| ≤ (R:ℤ) := by split <;> simp [hv]
    have hc : |if cross j i then w else 0| ≤ (R:ℤ) := by split <;> simp [hw]
    obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
    obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
    change _ ≤ (M.events L a j u v w i).time ∧ (M.events L a j u v w i).time < _
    rw [events_time]
    change _ ≤ (if i.1.2.2 = 0 then 2*(L:ℤ)-1+2*y else 6*(L:ℤ)-1-2*y) + dt j v w i ∧
      (if i.1.2.2 = 0 then 2*(L:ℤ)-1+2*y else 6*(L:ℤ)-1-2*y) + dt j v w i < _
    by_cases h : i.1.2.2 = 0 <;> simp only [dt,h,ite_true,ite_false] <;> omega
  have hbound (i : Mark) : 0 ≤ t i ∧ t i < (markerPeriod L).val := by
    have h := hwindow i
    rw [markerPeriod_val (by omega : 0 < L)]
    by_cases hi : i.1.2.2 = 0 <;> simp only [hi,ite_true,ite_false] at h <;> omega
  intro i i' he
  have hm := (ZMod.intCast_eq_intCast_iff' (t i) (t i') (markerPeriod L).val).mp he
  rw [Int.emod_eq_of_lt (hbound i).1 (hbound i).2,
    Int.emod_eq_of_lt (hbound i').1 (hbound i').2] at hm
  have ha := hwindow i
  have hb := hwindow i'
  have bit (r : ZMod 2) := (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r
  rcases bit i.1.2.2 with hi | hi <;> rcases bit i'.1.2.2 with hi' | hi' <;>
    simp [hi,hi'] at ha hb ⊢ <;> omega

end Marks
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band
end
