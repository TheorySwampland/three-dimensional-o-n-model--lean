module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.History.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.History.Angle

/-! Deleting once in a parent and processing one first failure
changes no answer outside that parent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset StatisticalMechanics
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}
    (ω : t.Ω U) {z : t.Stops U} {S : Finset ↥(t.B U)} {i : ℕ} {p : Site × ℕ}

variable {a : ↥(t.B U)}

theorem other_outside (hs : z ∈ t.safe ω i) (ha : a ∈ t.active ω i z) (hn : a ∉ S)
    {b : ↥(t.B U)} (hb : b ∈ t.active ω i z ∩ S) :
    location t.r ω b ∉ t.parent (location t.r ω a) i :=
  disjoint_left.mp (t.active_disjoint ω hs (mem_inter.mp hb).1 ha
    (fun h => hn (h ▸ (mem_inter.mp hb).2))) (t.center_mem _ _)

theorem inside_issued (hs : z ∈ t.safe ω i) (ha : a ∈ t.active ω i z) (hn : a ∉ S) :
    Record.inside t (location t.r ω a) i (t.issued ω i S z) =
      Record.inside t (location t.r ω a) i (t.prior ω z i) := by
  ext p
  rw [Record.mem_inside,Record.mem_inside]
  constructor
  · rintro ⟨hp,h⟩
    rcases (t.mem_issued ω).mp hp with ⟨hp,_⟩ | ⟨b,hb,hb',_,rfl⟩
    · exact ⟨hp,h⟩
    exact (t.other_outside ω hs ha hn (mem_inter.mpr ⟨hb,hb'⟩) h).elim
  · rintro ⟨hp,h⟩
    refine ⟨(t.mem_issued ω).mpr (Or.inl ⟨hp,fun b hb => ?_⟩),h⟩
    have hba : b ≠ a := fun he => hn (he ▸ (mem_inter.mp hb).2)
    exact disjoint_left.mp (t.active_disjoint ω hs ha (mem_inter.mp hb).1 hba.symm) h

theorem mem_visit (hs : z ∈ t.safe ω i) (ha : a ∈ t.active ω i z) (hn : a ∉ S) :
    p ∈ t.issued ω i (insert a S) z ↔
      ((z a).val = i ∧ (location t.r ω a,i) = p) ∨
        p ∈ Record.outside t (location t.r ω a) i (t.issued ω i S z) := by
  rw [t.mem_issued,Record.mem_outside]
  constructor
  · rintro (⟨hp,ho⟩ | ⟨b,hb,hb',hz,rfl⟩)
    · refine Or.inr ⟨(t.mem_issued ω).mpr (.inl ⟨hp,fun b h => ho b ?_⟩),
        ho a (mem_inter.mpr ⟨ha,mem_insert_self ..⟩)⟩
      exact mem_inter.mpr ⟨(mem_inter.mp h).1,mem_insert_of_mem (mem_inter.mp h).2⟩
    · rcases mem_insert.mp hb' with rfl | h
      · exact .inl ⟨hz,rfl⟩
      exact .inr ⟨(t.mem_issued ω).mpr (.inr ⟨b,hb,h,hz,rfl⟩),
        t.other_outside ω hs ha hn (mem_inter.mpr ⟨hb,h⟩)⟩
  · rintro (⟨he,rfl⟩ | ⟨hp,ho⟩)
    · exact .inr ⟨a,ha,mem_insert_self ..,he,rfl⟩
    rcases (t.mem_issued ω).mp hp with ⟨hp,h⟩ | ⟨b,hb,hb',he,rfl⟩
    · refine .inl ⟨hp,fun b hb => ?_⟩
      rcases mem_inter.mp hb with ⟨hb,hb'⟩
      rcases mem_insert.mp hb' with rfl | hm
      · exact ho
      exact h b (mem_inter.mpr ⟨hb,hm⟩)
    · exact .inr ⟨b,hb,mem_insert_of_mem hb',he,rfl⟩

theorem issued_stop (hs : z ∈ t.safe ω i) (ha : a ∈ t.selected ω)
    (hn : a ∉ S) (hz : (z a).val = i) :
    t.issued ω i (insert a S) z =
      insert (location t.r ω a,i) (Record.outside t (location t.r ω a) i (t.issued ω i S z)) := by
  ext p
  rw [t.mem_visit ω hs ((t.mem_active ω).mpr ⟨ha,hz.ge⟩) hn,mem_insert,hz,
    eq_self,true_and,eq_comm (a := p)]

theorem issued_continue (hs : z ∈ t.safe ω i) (ha : a ∈ t.selected ω)
    (hn : a ∉ S) (hz : (z a).val = i) {l : t.StopIndex} (hl : i < l.val) :
    t.issued ω i (insert a S) (Function.update z a l) =
      Record.outside t (location t.r ω a) i (t.issued ω i S z) := by
  have hs' := (t.safe_adapted ω i _ _ (t.alive_update z a hz.ge hl.le)).mpr hs
  have ha' : a ∈ t.active ω i (Function.update z a l) :=
    (t.mem_active ω).mpr ⟨ha,by rw [Function.update_self]; exact hl.le⟩
  ext p
  rw [t.mem_visit ω hs' ha' hn,(t.state_before ω hn hz.ge hl.le).2]
  simp only [Function.update_self,hl.ne',false_and,false_or]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
