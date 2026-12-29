module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Position
import Mathlib.Tactic.FinCases

/-! Every incident edge of the reflected triangle occupies one of the
six ordinary lattice slots. Several slots may name the same edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Seam

variable {m L : ℕ+}

private theorem wrap_axis (i j : Fin 2) {a : ℤ} (v : ℤ) (h : Valid m a) :
    (Cell.wrap (shape m) i j a v).coord j = a := by
  simp only [Cell.wrap,shape,ite_true]
  exact Int.emod_eq_of_lt h.1 h.2

private theorem wrap_other (i j : Fin 2) (a : ℤ) {v : ℤ} (h : Valid m v) :
    (Cell.wrap (shape m) i j a v).coord (other j) = v := by
  simp only [Cell.wrap,shape,ite_eq_right (other_ne j)]
  exact Int.emod_eq_of_lt h.1 h.2

private def wallEdge (v : Point m L) (i j k : Fin 2) : Edge m L :=
  ((v.1,Cell.wrap (shape m) i j ((m.val:ℤ)-1) (v.2.coord (other k))),j.succ)

private def slot (v : Point m L) (a : Fin 3 × Bool) : Edge m L :=
  Fin.cases
    (if a.2 then (v,0) else ((v.1-1,v.2),0))
    (fun j => if a.2 then
      if v.2.coord j + 1 < m.val then (v,j.succ) else wallEdge v 0 j j
    else
      if 0 < v.2.coord j then
        ((v.1,Cell.wrap (shape m) v.2.tile j (v.2.coord j-1) (v.2.coord (other j))),j.succ)
      else wallEdge v 1 v.2.tile j)
    a.1

private theorem cut_slot (x : Point m L) (j k : Fin 2) (hx : m.val ≤ x.2.coord j+1) :
    ∃ a, slot (join j k x) a = (x,j.succ) := by
  let v := join j k x
  let i := x.2.tile
  let q := normal i j k
  have hv : Valid m (x.2.coord (other j)) := x.2.valid _
  have hm : (0:ℤ) < m.val := by exact_mod_cast m.pos
  have h0 : Valid m 0 := ⟨le_rfl,hm⟩
  have ht : v.2.tile = piece i j k := rfl
  have hn : v.2.coord q = depth m i 0 := position_normal m i j k _ h0
  have hq : v.2.coord (other q) = x.2.coord (other j) :=
    position_tangent m i j k 0 hv
  have he : wallEdge v i j q = (x,j.succ) := by
    refine Prod.ext ?_ rfl
    refine Prod.ext rfl ?_
    change Cell.wrap (shape m) i j ((m.val:ℤ)-1) (v.2.coord (other q)) = x.2
    refine Cell.ext_axis j ?_ ?_ ?_
    · rfl
    · have hm' : Valid m ((m.val:ℤ)-1) := ⟨by omega,by omega⟩
      rw [wrap_axis i j _ hm']
      have h := (x.2.valid j).2
      change x.2.coord j < m.val at h
      omega
    · rw [hq, wrap_other i j _ hv]
  by_cases h : i = 0
  · have haxis : q = j := ite_eq_left h
    have hwall : ¬ v.2.coord j + 1 < m.val := by
      rw [← haxis, hn, depth, ite_eq_left h]
      omega
    refine ⟨(j.succ,true),?_⟩
    change (if v.2.coord j + 1 < m.val then (v,j.succ) else wallEdge v 0 j j) = _
    rw [ite_eq_right hwall]
    simpa only [h,haxis] using he
  · have hi : i = 1 := by
      rcases either_axis 0 i with hi|hi
      · exact (h hi).elim
      · exact hi
    have haxis : q = k := ite_eq_right h
    have hvx : v.2.tile = j := ht.trans (ite_eq_right h)
    have hwall : ¬ 0 < v.2.coord k := by
      rw [← haxis, hn, depth, ite_eq_right h]
      simp
    refine ⟨(k.succ,false),?_⟩
    change (if 0 < v.2.coord k then _ else wallEdge v 1 v.2.tile k) = _
    rw [ite_eq_right hwall, hvx]
    simpa only [hi,haxis] using he

private theorem ordinary_space (x : Point m L) (j : Fin 2) :
    (ordinary m L).stop (x,j.succ) = (x.1,(Gluing.flat (shape m)).step j x.2) := by
  fin_cases j <;> rfl

private theorem ordinary_slot (x : Point m L) (j : Fin 2) (hx : x.2.coord j+1 < m.val) :
    ∃ a, slot ((ordinary m L).stop (x,j.succ)) a = (x,j.succ) := by
  rw [ordinary_space]
  let s := Gluing.flat (shape m)
  let v : Point m L := (x.1,s.step j x.2)
  have ⟨ht,hc⟩ := s.step_inner hx
  have hn : v.2.coord j = x.2.coord j+1 := by
    change (s.step j x.2).coord j = _
    rw [hc,Function.update_self]
  have hq : v.2.coord (other j) = x.2.coord (other j) := by
    change (s.step j x.2).coord (other j) = _
    rw [hc,Function.update_of_ne (other_ne j)]
  have hx0 := (x.2.valid j).1
  refine ⟨(j.succ,false),?_⟩
  change (if 0 < v.2.coord j then
      ((v.1,Cell.wrap (shape m) v.2.tile j (v.2.coord j-1) (v.2.coord (other j))),j.succ)
    else wallEdge v 1 v.2.tile j) = _
  rw [ite_eq_left (show 0 < v.2.coord j by rw [hn]; omega)]
  refine Prod.ext ?_ rfl
  refine Prod.ext rfl ?_
  change Cell.wrap (shape m) v.2.tile j (v.2.coord j-1) (v.2.coord (other j)) = x.2
  refine Cell.ext_axis j ?_ ?_ ?_
  · exact ht
  · rw [hn,add_sub_cancel_right]
    exact wrap_axis _ _ _ (x.2.valid j)
  · rw [hq]
    exact wrap_other _ _ _ (x.2.valid (other j))

private theorem edge_slot (v : Point m L) (e : Edge m L)
    (he : (graph m L).start e = v ∨ (graph m L).stop e = v) :
    ∃ a, slot v a = e := by
  rcases e with ⟨x,label⟩
  revert he
  refine Fin.cases ?_ (fun j => ?_) label
  · have hw : (x,0) ∉ vertical (shape m) L := by
      intro hw
      obtain ⟨j,hj,_⟩ := mem_vertical.mp hw
      exact j.succ_ne_zero hj.symm
    obtain ⟨hs,ht⟩ := off_cut (x,0) hw
    rw [hs,ht]
    change x = v ∨ (x.1+1,x.2) = v → _
    rintro (rfl | rfl)
    · exact ⟨(0,true),rfl⟩
    · refine ⟨(0,false),Prod.ext (Prod.ext ?_ rfl) rfl⟩
      exact add_sub_cancel_right x.1 1
  by_cases hx : m.val ≤ x.2.coord j+1
  · obtain ⟨hs,ht⟩ := on_cut x j hx
    rw [hs,ht]
    rintro (rfl | rfl)
    · exact cut_slot x j 0 hx
    · exact cut_slot x j 1 hx
  have hw : (x,j.succ) ∉ vertical (shape m) L := by
    rintro hw
    obtain ⟨k,hk,hb⟩ := mem_vertical.mp hw
    have hkj : k = j := Fin.succ_inj.mp hk.symm
    subst k
    exact hx hb
  obtain ⟨hs,ht⟩ := off_cut (x,j.succ) hw
  rw [hs,ht]
  change x = v ∨ (ordinary m L).stop (x,j.succ) = v → _
  rintro (rfl | rfl)
  · refine ⟨(j.succ,true),?_⟩
    exact ite_eq_left (lt_of_not_ge hx)
  · exact ordinary_slot x j (lt_of_not_ge hx)

theorem degree (m L : ℕ+) (v : Point m L) :
    (Finset.univ.filter (fun e => (graph m L).start e = v ∨ (graph m L).stop e = v)).card ≤ 6 := by
  have hsub : (Finset.univ.filter (fun e => (graph m L).start e = v ∨ (graph m L).stop e = v)) ⊆
      Finset.univ.image (slot v) := by
    intro e he
    obtain ⟨a,ha⟩ := edge_slot v e (Finset.mem_filter.mp he).2
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,ha⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [Fintype.card_prod]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
