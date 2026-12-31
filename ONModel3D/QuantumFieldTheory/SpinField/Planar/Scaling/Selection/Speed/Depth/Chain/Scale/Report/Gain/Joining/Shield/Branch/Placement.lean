module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Rank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Contact

/-! A cut at the earliest occupied level can only meet older
registrations or another site at that level. This constructs the
forest used for the branch count from the actual positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Shield.Lattice (Space)

variable {X M : Type} {R : Register X}

structure Placement (R : Register X) (M : Type) where
  event : Finset M
  birth : M → ℕ
  pos : M → Space
  cell : ℕ → M → X
  inherit_cell : ∀ j m, cell (j+1) m = R.parent j (cell j m)
  stopped : ∀ j i, i ∈ R.stops j → ∃ m, m ∉ event ∧ birth m = j ∧ cell j m = i
  new_cell : ∀ j i, i ∈ R.added j → ∃ m ∈ event, birth m = j ∧ cell (j+1) m = i
  root : ∀ m, m ∉ event → cell (birth m) m ∈ R.stops (birth m)
  antichain : ∀ m i j, cell i m ∈ R.stops i → cell j m ∈ R.stops j → i = j

namespace Placement

variable (P : Placement R M)

def layer (j : ℕ) := P.event.filter fun x => P.birth x = j

def starts (j : ℕ) (l : ℝ) := (P.layer j).filter fun m =>
  ∃ i ∈ R.current j, ∀ e, P.cell j e = i → dist (P.pos m) (P.pos e) ≤ l

def contacts (j : ℕ) (l : ℝ) (e : M) := (P.layer j).filter fun m =>
  dist (P.pos m) (P.pos e) ≤ l

theorem occupied (j : ℕ) : ∀ i ∈ R.current j, ∃ m, P.cell j m = i ∧
    P.birth m ≤ j ∧ (m ∈ P.event → P.birth m < j) := by
  have hs (j : ℕ) (i) (hi : i ∈ R.stops j) : ∃ m, P.cell j m = i ∧
      P.birth m ≤ j ∧ (m ∈ P.event → P.birth m < j) := by
    obtain ⟨m,hm,he,hc⟩ := P.stopped _ _ hi
    exact ⟨m,hc,he.le,fun h => (hm h).elim⟩
  induction j with
  | zero =>
    rw [Register.current,R.empty,empty_union]
    exact hs 0
  | succ j ih =>
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · rw [R.step] at hi
      rcases mem_union.mp hi with hi|hi
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
        obtain ⟨m,hc,he,_⟩ := ih x hx
        exact ⟨m,by rw [P.inherit_cell,hc],by omega,fun _ => by omega⟩
      obtain ⟨m,_,he,hc⟩ := P.new_cell j i hi
      exact ⟨m,hc,by omega,fun _ => by omega⟩
    exact hs _ _ hi

theorem arrivals {l : ℕ → ℝ}
    (h : ∀ j, Attached (P.contacts j (l j)) (P.starts j (l j)) (P.layer j)) :
    Arrivals P.event (fun x y => P.birth y ≤ P.birth x ∧ dist (P.pos x) (P.pos y) ≤ l (P.birth x)) := by
  intro U hu hn
  obtain ⟨m,hm,hl⟩ := exists_min_image U P.birth hn
  let j := P.birth m
  let T := U ∩ P.layer j
  have ht : T.Nonempty := ⟨m,mem_inter.mpr ⟨hm,mem_filter.mpr ⟨hu hm,rfl⟩⟩⟩
  obtain ⟨x,hx,ha⟩ := h j T inter_subset_right ht
  obtain ⟨hx,hj⟩ := mem_inter.mp hx
  refine ⟨x,hx,?_⟩
  change ∃ y ∉ U, P.birth y ≤ P.birth x ∧ dist (P.pos x) (P.pos y) ≤ l (P.birth x)
  rw [(mem_filter.mp hj).2]
  rcases ha with ha|⟨e,he,hn,hd⟩
  · obtain ⟨i,hi,hd⟩ := (mem_filter.mp ha).2
    obtain ⟨e,hc,hb,hp⟩ := P.occupied _ _ hi
    exact ⟨e,fun he => (not_lt.mpr (hl e he)) (hp (hu he)),hb,hd e hc⟩
  exact ⟨e,fun hy => hn (mem_inter.mpr ⟨hy,he⟩),(mem_filter.mp he).2.le,(mem_filter.mp hd).2⟩

theorem forest {l : ℕ → ℝ}
    (h : ∀ j, Attached (P.contacts j (l j)) (P.starts j (l j)) (P.layer j)) :
    ∃ F : Forest M, ∃ H : Position R F, H.cell = P.cell ∧ F.pos = P.pos ∧
      F.event = P.event ∧ F.birth = P.birth ∧ ∀ j, ∀ x ∈ F.present j, F.length x ≤ l j := by
  obtain ⟨F,he,hp,hb,hl⟩ := (P.arrivals h).forest
  let H : Position R F := {
    cell := P.cell
    inherit_cell := P.inherit_cell
    stopped := fun j i hi => by
      obtain ⟨m,_,hm,hc⟩ := P.stopped j i hi
      exact ⟨m,by rw [hb,hm],hc⟩
    new_cell := fun j i hi => by
      obtain ⟨m,hm,ht,hc⟩ := P.new_cell j i hi
      rw [Forest.present,he,hb]
      exact ⟨m,mem_filter.mpr ⟨hm,ht⟩,hc⟩
    root := by rw [he,hb]; exact P.root
    antichain := P.antichain }
  exact ⟨F,H,rfl,hp,he,hb,hl⟩

end Placement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
