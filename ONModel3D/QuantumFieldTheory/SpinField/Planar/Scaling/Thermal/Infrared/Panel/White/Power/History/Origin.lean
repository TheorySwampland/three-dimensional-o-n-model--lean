module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.History.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Selection.Choice

/-! Trace the origin of each issued pilot back to its selected center
and its actual first exit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset StatisticalMechanics
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}
    (ω : t.Ω U) {z : t.Stops U} {S : Finset ↥(t.B U)} {i : ℕ} {p : Site × ℕ}

theorem mem_issued : p ∈ t.issued ω i S z ↔
    (p ∈ t.prior ω z i ∧ ∀ b ∈ t.active ω i z ∩ S, p.1 ∉ t.parent (location t.r ω b) i) ∨
    ∃ a ∈ t.active ω i z, a ∈ S ∧ (z a).val = i ∧ (location t.r ω a,i) = p := by
  rw [issued,deposit,mem_union,mem_filter,mem_image]
  refine or_congr Iff.rfl (exists_congr fun a => ?_)
  rw [mem_sdiff,mem_inter]
  constructor
  · rintro ⟨⟨⟨ha,hS⟩,hn⟩,he⟩
    have hi := ((t.mem_active ω).mp ha).2
    have hj : ¬ i+1 ≤ (z a).val :=
      fun h => hn ((t.mem_active ω).mpr ⟨((t.mem_active ω).mp ha).1,h⟩)
    exact ⟨ha,hS,by omega,he⟩
  · rintro ⟨ha,hS,h,he⟩
    exact ⟨⟨⟨ha,hS⟩,fun hh => by have := ((t.mem_active ω).mp hh).2; omega⟩,he⟩

theorem prior_origin (hp : p ∈ t.prior ω z i) :
    p.2 < i ∧ ∃ a ∈ t.selected ω, p.1 = location t.r ω a ∧ p.2 = (z a).val := by
  induction i with
  | zero => simp [prior] at hp
  | succ i ih =>
    change p ∈ t.issued ω i (t.selected ω) z at hp
    rcases (t.mem_issued ω).mp hp with ⟨h,_⟩ | ⟨a,_,ha,he,rfl⟩
    · exact ⟨Nat.lt_succ_of_lt (ih h).1,(ih h).2⟩
    · exact ⟨Nat.lt_succ_self _,a,ha,rfl,he.symm⟩

theorem issued_origin (hp : p ∈ t.issued ω i S z) :
    p.2 ≤ i ∧ ∃ a ∈ t.selected ω, p.1 = location t.r ω a ∧ p.2 = (z a).val := by
  rcases (t.mem_issued ω).mp hp with ⟨h,_⟩ | ⟨a,ha,_,he,rfl⟩
  · exact ⟨(t.prior_origin ω h).1.le,(t.prior_origin ω h).2⟩
  · exact ⟨le_rfl,a,t.active_selected ω i z ha,rfl,he.symm⟩

theorem prior_injective (z : t.Stops U) (i : ℕ) :
    Set.InjOn Prod.fst (t.prior ω z i : Set (Site × ℕ)) := by
  intro p hp q hq he
  obtain ⟨_,a,_,ha,h₁⟩ := t.prior_origin ω hp
  obtain ⟨_,b,_,hb,h₂⟩ := t.prior_origin ω hq
  have hab := t.location_injective ω (ha.symm.trans (he.trans hb))
  exact Prod.ext he (h₁.trans (hab.symm ▸ h₂.symm))

theorem prior_card (z : t.Stops U) (i : ℕ) : (t.prior ω z i).card ≤ (t.selected ω).card := by
  apply le_trans _ (card_image_le (s := t.selected ω)
    (f := fun a => (location t.r ω a,(z a).val)))
  apply card_le_card
  intro p hp
  obtain ⟨_,a,ha,h₁,h₂⟩ := t.prior_origin ω hp
  exact mem_image.mpr ⟨a,ha,Prod.ext h₁.symm h₂.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
