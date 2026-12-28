module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Many

/-! Transport any finite list of disjoint connections to the sign network. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Band.Path Construction.WallGate
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal internal_mono)

variable {r : Region} {l : Schedule}

private theorem request_aux (τ : BondState (D r))
    (hl : ∀ a ∈ l, a.2.1 ∈ cubeWall r.s ∧ a.2.2 ∈ cubeWall r.L) :
    ∃ p : Requests (A r), p.length = l.length ∧
      (∀ a ∈ p, Across (S r) (T r) a) ∧
      (∀ a ∈ p, ∃ (i : Fin 2) (x : ↥(A r)) (y : Site), (i,x.val,y) ∈ l ∧
        a.1 = node (restrict τ) i x) ∧
      ∀ b, Central b → Links (localState τ b) l → (inner (restrict τ)).Pairs b p := by
  induction l with
  | nil =>
    exact ⟨[], rfl, by simp, by simp, fun _ _ _ => trivial⟩
  | cons a l ih =>
    rcases a with ⟨i, x, y⟩
    have hw : x ∈ cubeWall r.s ∧ y ∈ cubeWall r.L := hl _ List.mem_cons_self
    have hs : x ∈ S r := wall_first hw.1
    have ht : y ∈ T r := wall_last hw.2
    let x' : ↥(A r) := ⟨x, (Finset.mem_inter.mp hs).1⟩
    let y' : ↥(A r) := ⟨y, (Finset.mem_sdiff.mp ht).1⟩
    let u := node (restrict τ) i x'
    let v := node (restrict τ) i y'

    obtain ⟨p,hp,ha,ho,hb⟩ := ih (fun a h => hl a (List.mem_cons_of_mem _ h))
    refine ⟨(u,v) :: p, congrArg Nat.succ hp, ?_, ?_, ?_⟩
    · intro a h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨rfl,owner_first hs,owner_last ht⟩
      exact ha a h
    · intro a h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨i,x',y,List.mem_cons_self,rfl⟩
      obtain ⟨j,z,w,hm,he⟩ := ho a h
      exact ⟨j,z,w,List.mem_cons_of_mem _ hm,he⟩
    · intro b hbl h
      rw [Links] at h
      refine ⟨linked_of_connected (x := x') (y := y') h.1, ?_, hb b hbl h.2.2⟩
      intro a he hc
      obtain ⟨j,z,w,hm,he'⟩ := ho a he
      rw [he'] at hc
      obtain ⟨hji,hc'⟩ := connected_of_linked hbl hc
      exact h.2.1 (j,z.val,w) hm hji hc'

theorem requests (τ : BondState (D r))
    (hl : ∀ a ∈ l, a.2.1 ∈ cubeWall r.s ∧ a.2.2 ∈ cubeWall r.L) :
    ∃ p : Requests (A r), p.length = l.length ∧
      (∀ a ∈ p, Across (S r) (T r) a) ∧
      ∀ b, Central b → Links (localState τ b) l → (inner (restrict τ)).Pairs b p := by
  obtain ⟨p,hp,ha,_,hb⟩ := request_aux τ hl
  exact ⟨p,hp,ha,hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge
end
