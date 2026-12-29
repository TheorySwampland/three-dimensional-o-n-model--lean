module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.History.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Record

/-! Retained stopping parents remain disjoint. At a fresh level the
active child contains no previously deposited answer. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset StatisticalMechanics
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}
    (ω : t.Ω U) {z : t.Stops U} {S : Finset ↥(t.B U)} {i : ℕ} {p : Site × ℕ}

theorem active_disjoint (hs : z ∈ t.safe ω i) {a b : ↥(t.B U)}
    (ha : a ∈ t.active ω i z) (hb : b ∈ t.active ω i z) (hne : a ≠ b) :
    Disjoint (t.parent (location t.r ω a) i) (t.parent (location t.r ω b) i) :=
  t.parent_disjoint _ (hs i le_rfl a ha b hb hne)

theorem prior_separated (hs : ∀ j < i, z ∈ t.safe ω j) :
    Record.Separated t (t.prior ω z i) := by
  induction i with
  | zero => exact Record.separated_empty t
  | succ i ih =>
    have h := ih fun j hj => hs j (by omega)
    have h₁ := hs i (Nat.lt_succ_self _)
    have h₂ {p : Site × ℕ} {a : ↥(t.B U)} (hp : p ∈ t.prior ω z i)
        (ha : a ∈ t.active ω i z)
        (ho : ∀ c ∈ t.active ω i z ∩ t.selected ω,
          p.1 ∉ t.parent (location t.r ω c) i) :
        Disjoint (t.parent p.1 p.2) (t.parent (location t.r ω a) i) :=
      t.parent_disjoint_of_not_mem (t.prior_origin ω hp).1.le
        (ho a (mem_inter.mpr ⟨ha,t.active_selected ω _ _ ha⟩))
    change Record.Separated t (t.issued ω i (t.selected ω) z)
    intro p q hp hq hne
    rcases (t.mem_issued ω).mp hp with ⟨hp,hout⟩ | ⟨a,ha,_,_,rfl⟩ <;>
      rcases (t.mem_issued ω).mp hq with ⟨hq,hout'⟩ | ⟨b,hb,_,_,rfl⟩
    · exact h hp hq hne
    · exact h₂ hp hb hout
    · exact (h₂ hq ha hout').symm
    · exact t.active_disjoint ω h₁ ha hb (fun h => hne (by rw [h]))

theorem prior_outside (hs : ∀ j < i, z ∈ t.safe ω j)
    (hp : p ∈ t.prior ω z i) {a : ↥(t.B U)} (ha : a ∈ t.active ω i z) :
    p.1 ∉ t.child (location t.r ω a) i := by
  cases i with
  | zero => simp [prior] at hp
  | succ i =>
    change p ∈ t.issued ω i (t.selected ω) z at hp
    have ha' := t.active_mono ω (Nat.le_succ i) ha
    rcases (t.mem_issued ω).mp hp with ⟨_,ho⟩ | ⟨b,hb,_,he,rfl⟩
    · exact ho a (mem_inter.mpr ⟨ha',t.active_selected ω _ _ ha⟩)
    · have hne : b ≠ a := by
        rintro rfl
        have := ((t.mem_active ω).mp ha).2
        omega
      exact disjoint_left.mp (t.active_disjoint ω (hs i (Nat.lt_succ_self i)) hb ha' hne)
        (t.center_mem _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
