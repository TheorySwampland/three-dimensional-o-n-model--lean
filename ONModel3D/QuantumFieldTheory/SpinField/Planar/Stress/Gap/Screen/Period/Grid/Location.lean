module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Grid.Definition

/-! # Coordinates for oriented edges in the periodic chart -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Grid

open StatisticalMechanics PhaseDiagram PhaseDiagram.Pressure
open PhaseDiagram.XY.Current (internalBonds mem_internal)


variable {L : ℕ} {x y : Site}

theorem transverse_val (h : dropTime x ∈ base L) : (transverse L x).val = dropTime x := by
  rw [transverse, dite_eq_left h]

theorem dropTime_add (x y : Site) : dropTime (x + y) = dropTime x + dropTime y := by
  rw [dropTime, Pi.add_apply, Pi.single_add, dropTime, dropTime]
  abel

theorem dropTime_sub (x y : Site) : dropTime (x - y) = dropTime x - dropTime y := by
  rw [eq_sub_iff_add_eq, ← dropTime_add, sub_add_cancel]

theorem dropTime_mem (hx : x ∈ box (4 * (L - 1))) : dropTime x ∈ base L := by
  refine mem_base.mpr ⟨(box_mem_iff _ _).mpr fun i => ?_, by simp [dropTime]⟩
  by_cases hi : i = 0
  · simp [hi, dropTime]
  simpa only [dropTime, Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero] using
    (box_mem_iff _ _).mp hx i

theorem eq_of_dropTime (ht : x 0 = y 0) (hs : dropTime x = dropTime y) : x = y := by
  rw [dropTime, dropTime, ht] at hs
  exact sub_left_inj.mp hs

theorem time_injective
    {a b : ℤ} (ha : -(L : ℤ) < a ∧ a < L) (hb : -(L : ℤ) < b ∧ b < L)
    (h : (a : Time L) = (b : Time L)) : a = b := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b _).mp h
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))).symm

def axis (e : Edge L (B L) (H L)) : Fin 3 :=
  e.2.elim (fun _ => 0) (fun h => h.val.2)

theorem horizontal (e : H L) : e.val.2 ≠ 0 := by
  intro he
  have ht := flat (v L e)
  change e.val.1 0 + (Pi.single e.val.2 (1 : ℤ) : Site) 0 = 0 at ht
  rw [he, Pi.single_eq_same, show e.val.1 0 = 0 from flat (u L e)] at ht
  omega

theorem directed (e : Edge L (B L) (H L)) :
    (stop (v L) e).1 = (start (u L) e).1 +
        ((Pi.single (axis e) 1 : Site) 0 : Time L) ∧
    (stop (v L) e).2.val = (start (u L) e).2.val + dropTime (Pi.single (axis e) 1) := by
  rcases e with ⟨t, z | h⟩
  · simp [stop, start, axis, dropTime]
  · have he : (Pi.single h.val.2 (1 : ℤ) : Site) 0 = 0 :=
      Pi.single_eq_of_ne (horizontal h).symm _
    simp [stop, start, axis, dropTime, he, u, v, target]

def Adjacent (p q : Vertex L (B L)) (i : Fin 3) : Prop :=
  q.1 = p.1 + ((Pi.single i 1 : Site) 0 : Time L) ∧
  q.2.val = p.2.val + dropTime (Pi.single i 1)

theorem connect {p q : Vertex L (B L)} {i : Fin 3} (h : Adjacent p q i) :
    ∃ e : Edge L (B L) (H L), start (u L) e = p ∧ stop (v L) e = q ∧ axis e = i := by
  obtain ⟨ht, hz⟩ := h
  by_cases hi : i = 0
  · subst i
    simp only [Pi.single_eq_same, Int.cast_one, dropTime, sub_self, add_zero] at ht hz
    exact ⟨(p.1, .inl p.2), rfl, Prod.ext ht.symm (Subtype.ext hz.symm), rfl⟩
  · have he : (Pi.single i (1 : ℤ) : Site) 0 = 0 := Pi.single_eq_of_ne (Ne.symm hi) _
    simp only [he, Int.cast_zero, add_zero, dropTime, Pi.single_zero, sub_zero] at ht hz
    let e : H L := ⟨(p.2.val, i), mem_internal.mpr ⟨p.2.property, by
      change p.2.val + Pi.single i 1 ∈ base L
      rw [← hz]
      exact q.2.property⟩⟩
    exact ⟨(p.1, .inr e), rfl, Prod.ext ht.symm (Subtype.ext hz.symm), rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Grid
end
