module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Grid.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Twist

/-! # Cutting the zero slice opens the standard free cylinder -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Grid

open StatisticalMechanics PhaseDiagram PhaseDiagram.Pressure
open PhaseDiagram.XY.Current (internalBonds mem_internal)


variable {L : ℕ}

def wrap (L : ℕ) (x : Site) : Vertex L (B L) :=
  (((x 0 + L : ℤ) : Time L), transverse L x)

theorem place_time (p : Vertex L (B L)) : place p 0 = (p.1.val : ℤ) - L := by
  rw [place, Pi.add_apply, Pi.single_eq_same, flat, zero_add]

theorem dropTime_place (p : Vertex L (B L)) : dropTime (place p) = p.2.val := by
  rw [dropTime, place_time, place, add_sub_cancel_right]

variable [NeZero L]

theorem wrap_place (p : Vertex L (B L)) : wrap L (place p) = p := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change (((place p 0 + L : ℤ) : Time L)) = p.1
    rw [place_time, sub_add_cancel, Int.cast_natCast, ZMod.natCast_zmod_val]
  · change (transverse L (place p)).val = p.2.val
    rw [transverse_val (by rw [dropTime_place]; exact p.2.property), dropTime_place]

theorem place_mem (p : inside L) : place p.val ∈ Current.standardCylinder (L - 1) := by
  have hlo := ZMod.val_pos.mpr p.property
  have hhi := p.val.1.val_lt
  rw [Current.standardCylinder, Finset.mem_filter, abs_le, place_time]
  refine ⟨(box_mem_iff _ _).mpr fun i => ?_, by omega⟩
  by_cases hi : i = 0
  · rw [hi, place_time]
    omega
  · simpa only [place, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero] using
      (box_mem_iff _ _).mp (mem_base.mp p.val.2.property).1 i

theorem wrap_time {x : Site} (hL : 2 ≤ L) (hx : x ∈ Current.standardCylinder (L - 1)) :
    ((wrap L x).1.val : ℤ) = x 0 + L ∧ (wrap L x).1 ≠ 0 := by
  have ha := abs_le.mp (Finset.mem_filter.mp hx).2
  have hu : ((wrap L x).1.val : ℤ) = x 0 + L := by
    change ((((x 0 + L : ℤ) : Time L).val) : ℤ) = _
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  exact ⟨hu, ZMod.val_pos.mp (by omega)⟩

theorem place_wrap {x : Site} (hL : 2 ≤ L) (hx : x ∈ Current.standardCylinder (L - 1)) :
    place (wrap L x) = x := by
  have hh := dropTime_mem (L := L) (Finset.mem_filter.mp hx).1
  apply eq_of_dropTime
  · rw [place_time, (wrap_time hL hx).1, add_sub_cancel_right]
  · rw [dropTime_place]
    exact transverse_val hh

def equiv (hL : 2 ≤ L) : inside L ≃ ↥(Current.standardCylinder (L - 1)) where
  toFun p := ⟨place p.val, place_mem p⟩
  invFun x := ⟨wrap L x.val, (wrap_time hL x.property).2⟩
  left_inv p := Subtype.ext (wrap_place p.val)
  right_inv x := Subtype.ext (place_wrap hL x.property)

theorem equiv_apply (hL : 2 ≤ L) (p : inside L) :
    (equiv hL p).val = place p.val := rfl

theorem equiv_symm_apply (hL : 2 ≤ L) (x : ↥(Current.standardCylinder (L - 1))) :
    ((equiv hL).symm x).val = wrap L x.val := rfl

/-! The cut edges and the internal cylinder bonds. -/


theorem time_add_one (hL : 2 ≤ L) (t : Time L) (ht : t + 1 ≠ 0) :
    (t + 1).val = t.val + 1 := by
  have h1 : (1 : Time L).val = 1 := ZMod.val_one'' (by omega)
  have h := ZMod.val_pos.mpr ht
  rw [ZMod.val_add, h1] at h ⊢
  have hs := t.val_lt
  apply Nat.mod_eq_of_lt
  by_contra! hn
  rw [show t.val + 1 = 2 * L by omega, Nat.mod_self] at h
  exact lt_irrefl _ h

theorem place_stop (hL : 2 ≤ L) {e : Edge L (B L) (H L)}
    (ht : (stop (v L) e).1 ≠ 0) :
    place (stop (v L) e) = place (start (u L) e) + Pi.single (axis e) 1 := by
  obtain ⟨ha, hb⟩ := directed e
  apply eq_of_dropTime
  · rw [place_time, Pi.add_apply, place_time, ha]
    rw [ha] at ht
    by_cases h : (0 : Fin 3) = axis e
    · have he : (Pi.single (axis e) 1 : Site) 0 = 1 := by rw [← h, Pi.single_eq_same]
      rw [he, Int.cast_one] at ht ⊢
      rw [time_add_one hL _ ht]
      omega
    · rw [Pi.single_eq_of_ne h, Int.cast_zero, add_zero, add_zero]
  · rw [dropTime_place, dropTime_add, dropTime_place, hb]

omit [NeZero L] in
theorem wrap_adjacent (i : Fin 3) {x : Site} (hx : x ∈ Current.standardCylinder (L - 1))
    (hy : x + Pi.single i 1 ∈ Current.standardCylinder (L - 1)) :
    Adjacent (wrap L x) (wrap L (x + Pi.single i 1)) i := by
  refine ⟨?_, ?_⟩
  · change ((((x + Pi.single i 1 : Site) 0 + L : ℤ) : Time L)) =
      (((x 0 + L : ℤ) : Time L)) + _
    rw [Pi.add_apply, add_right_comm, Int.cast_add]
  · change (transverse L (x + Pi.single i 1)).val = (transverse L x).val + _
    rw [transverse_val (dropTime_mem (Finset.mem_filter.mp hy).1),
      transverse_val (dropTime_mem (Finset.mem_filter.mp hx).1), dropTime_add]

abbrev FreeBond (L : ℕ) := ↥(internalBonds (Current.standardCylinder (L - 1)))

def freeBond (hL : 2 ≤ L) (e : insideEdge L) : FreeBond L :=
  ⟨(place (start (u L) e.val), axis e.val), mem_internal.mpr
    ⟨place_mem ⟨_,e.property.1⟩, by
      change place (start (u L) e.val) + Pi.single (axis e.val) 1 ∈ _
      rw [← place_stop hL e.property.2]
      exact place_mem ⟨_,e.property.2⟩⟩⟩

theorem freeBond_injective (hL : 2 ≤ L) : Function.Injective (freeBond hL) := by
  intro e f h
  have hs : place (start (u L) e.val) = place (start (u L) f.val) :=
    congrArg (fun b : FreeBond L => b.val.1) h
  have ht := congrArg (wrap L) hs
  rw [wrap_place, wrap_place] at ht
  exact Subtype.ext (edge_start_axis ht (congrArg (fun b : FreeBond L => b.val.2) h))

theorem freeBond_surjective (hL : 2 ≤ L) : Function.Surjective (freeBond hL) := by
  rintro ⟨⟨x,i⟩,hx⟩
  obtain ⟨ha,hb⟩ := mem_internal.mp hx
  change x ∈ Current.standardCylinder (L - 1) at ha
  change x + Pi.single i 1 ∈ Current.standardCylinder (L - 1) at hb
  obtain ⟨e, hs, ht, hd⟩ := connect (wrap_adjacent i ha hb)
  have h₁ : (start (u L) e).1 ≠ 0 := by rw [hs]; exact (wrap_time hL ha).2
  have h₂ : (stop (v L) e).1 ≠ 0 := by rw [ht]; exact (wrap_time hL hb).2
  refine ⟨⟨e, h₁, h₂⟩, Subtype.ext (Prod.ext ?_ hd)⟩
  change place (start (u L) e) = x
  rw [hs, place_wrap hL ha]

def edgeEquiv (hL : 2 ≤ L) : insideEdge L ≃ FreeBond L :=
  Equiv.ofBijective (freeBond hL) ⟨freeBond_injective hL, freeBond_surjective hL⟩

theorem edgeEquiv_start (hL : 2 ≤ L) (e : insideEdge L) :
    (edgeEquiv hL e).val.1 = place (start (u L) e.val) := rfl

theorem edgeEquiv_stop (hL : 2 ≤ L) (e : insideEdge L) :
    target (edgeEquiv hL e).val = place (stop (v L) e.val) :=
  (place_stop hL e.property.2).symm

/-! Coordinates of the two end slices. -/


abbrev Face (L : ℕ) (n : ℤ) :=
  {x : ↥(Current.standardCylinder (L - 1)) // x.val 0 = n}

def layer (hL : 2 ≤ L) {t : Time L} (ht : t ≠ 0)
    {n : ℤ} (hn : (t.val : ℤ) - L = n) : B L ≃ Face L n where
  toFun z := ⟨equiv hL ⟨(t,z), ht⟩, (place_time (t,z)).trans hn⟩
  invFun x := (wrap L x.val.val).2
  left_inv z := congrArg Prod.snd (wrap_place (t,z))
  right_inv x := by
    have he : (wrap L x.val.val).1 = t := by
      apply ZMod.val_injective
      have hs := (wrap_time hL x.val.property).1
      rw [x.property] at hs
      omega
    apply Subtype.ext
    apply Subtype.ext
    change place (t,(wrap L x.val.val).2) = x.val.val
    rw [← he]
    exact place_wrap hL x.val.property

omit [NeZero L] in
theorem one_val (hL : 2 ≤ L) : (1 : Time L).val = 1 := ZMod.val_one'' (by omega)

omit [NeZero L] in
theorem one_ne (hL : 2 ≤ L) : (1 : Time L) ≠ 0 :=
  ZMod.val_pos.mp (by rw [one_val hL]; exact Nat.zero_lt_one)

theorem neg_one_val (hL : 2 ≤ L) : (-1 : Time L).val = 2 * L - 1 := by
  rw [ZMod.neg_val, ite_eq_right (one_ne hL), one_val hL]

def bottom (hL : 2 ≤ L) : B L ≃ Face L (-((L - 1 : ℕ) : ℤ)) :=
  layer hL (one_ne hL) (by rw [one_val hL]; omega)

def top (hL : 2 ≤ L) : B L ≃ Face L ((L - 1 : ℕ) : ℤ) :=
  layer hL (neg_ne_zero.mpr (one_ne hL)) (by rw [neg_one_val hL]; omega)

theorem bottom_apply (hL : 2 ≤ L) (z : B L) :
    (bottom hL z).val.val = place (1,z) := rfl

theorem top_apply (hL : 2 ≤ L) (z : B L) :
    (top hL z).val.val = place (-1,z) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Grid
end
