module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Frame

/-! The two physical coordinate maps. The field graph may have
contracted a remote block, but a jump with endpoint in the intact
window still moves by exactly one lattice step. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram Critical
open NonGaussian.Bridge (freeGraph)
open Arrival (place cube)
open Ring.Patch (oneRoot)

variable {β : ℝ} {N u : ℕ} {w : Site}

theorem self_place (w : Site) (x : ↥(box N)) : place N w (x.val-w) = x := by
  have he : w+(x.val-w) = x.val := by abel
  apply Subtype.ext
  rw [place,dite_eq_left (show w+(x.val-w) ∈ box N by rw [he]; exact x.property)]
  exact he

theorem ordinary_frame (hb : 0 ≤ β) {S : Finset ↥(box N)}
    (hs : ∀ x ∈ S, x.val-w ∉ box u) :
    Frame (freeGraph hb (box N)) id S (fun i => i.val-w) w u := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,fun x _ => self_place w x,hs,?_⟩
  intro i j he _
  rw [sub_sub_sub_cancel_right]
  exact Linear.step_norm he

def optionPos (v w : Site) (i : Option ↥(box N)) : Site :=
  i.elim v (fun x => x.val-w)

theorem jump_sites (hb : 0 ≤ β) {I : Type} [DecidableEq I]
    {π : ↥(box N) → I} {i j : I}
    (he : (Ring.identify (freeGraph hb (box N)) π).jump i j ≠ 0) :
    ∃ x y, π x = i ∧ π y = j ∧ ‖x.val-y.val‖ = 1 := by
  obtain ⟨⟨e,d⟩,_,hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  split at hh
  · rename_i hd
    obtain ⟨rfl,rfl⟩ := hd
    let G := freeGraph hb (box N)
    have hu : ‖(G.left e).val - (G.right e).val‖ = 1 := by
      change ‖e.val.1 - (e.val.1 + Pi.single e.val.2 1)‖ = 1
      rw [norm_sub_rev,add_sub_cancel_left,Pi.norm_single,norm_one]
    cases d
    · exact ⟨G.left e,G.right e,rfl,rfl,hu⟩
    · exact ⟨G.right e,G.left e,rfl,rfl,(norm_sub_rev _ _).trans hu⟩
  · exact (hh rfl).elim

theorem identified_frame (hb : 0 ≤ β) {v : Site} (hv : v ∉ box u)
    {R : Finset ↥(box N)} {S : Finset (Option ↥(box N))}
    (hR : ∀ x ∈ R, x.val-w ∉ box (u+1))
    (hs : ∀ i ∈ S, optionPos v w i ∉ box u) :
    Frame (Ring.identify (freeGraph hb (box N)) (oneRoot R))
      (oneRoot R) S (optionPos v w) w u := by
  have hp (x : ↥(box N)) (hx : x.val-w ∈ box (u+1)) : oneRoot R x = some x :=
    ite_eq_right (fun h => hR x h hx)
  have hq (x : ↥(box N)) (hx : optionPos v w (oneRoot R x) ∈ box u) :
      oneRoot R x = some x := by
    refine ite_eq_right fun hm => hv ?_
    rw [show oneRoot R x = none from ite_eq_left hm] at hx
    exact hx
  refine ⟨fun x hx => ?_,fun x hx => ?_,?_,hs,?_⟩
  · rw [hp x (Cut.box_subset (Nat.le_succ _) hx)]
    rfl
  · rw [hq x hx]
    rfl
  · rintro (_|x) hx
    · exact (hv hx).elim
    change oneRoot R (place N w (x.val-w)) = some x
    rw [self_place]
    exact hp x (Cut.box_subset (Nat.le_succ _) hx)
  · intro i j he hj
    obtain ⟨x,y,rfl,rfl,hxy⟩ := jump_sites hb he
    have hye := hq y hj
    rw [hye] at hj ⊢
    have hy : y.val-w ∈ box u := hj
    have hx : x.val-w ∈ box (u+1) := by
      have hd := norm_le_norm_sub_add (x.val-w) (y.val-w)
      rw [sub_sub_sub_cancel_right,hxy] at hd
      rw [mem_box_norm,Nat.cast_add,Nat.cast_one,add_comm (u:ℝ)]
      exact hd.trans (add_le_add le_rfl (mem_box_norm.mp hy))
    rw [hp x hx]
    change ‖x.val-w-(y.val-w)‖ = 1
    rwa [sub_sub_sub_cancel_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
