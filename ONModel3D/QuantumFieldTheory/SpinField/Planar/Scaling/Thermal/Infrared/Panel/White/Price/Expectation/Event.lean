module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Selection.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.History.Origin

/-! An active center and a prescribed table of earlier stops under the true plan. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset MeasureTheory StatisticalMechanics
open Equator.Window.Ramp.Budget.Geometry
open Equator.Window.Ramp.Budget.Plan.Scale
open scoped BigOperators
variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)

def debitEvent (U : Finset Site) (i : ℕ) (x : Site) (S : Finset (Site × ℕ)) :
    Set (t.Ω U × t.Stops U) :=
  {w | (∃ a ∈ t.active w.1 i w.2, (w.1.2 a).val = x) ∧
    ∀ p ∈ S, ∃ b ∈ t.selected w.1, (w.1.2 b).val = p.1 ∧ (w.2 b).val = p.2}

theorem cellDraw_injective {U : Finset Site} (ω : t.Ω U) :
    Function.Injective (fun a : ↥(t.B U) => (ω.2 a).val) :=
  fun _ _ he => t.location_injective ω (congrArg (corner t.r) he)

theorem debitEvent_le {U : Finset Site} {i : ℕ} (hi : i ≤ t.f)
    (x : Site) (S : Finset (Site × ℕ)) (hS : ∀ p ∈ S, p.2 < i) :
    (t.plans U).real (t.debitEvent U i x S) ≤ t.cost i * ∏ p ∈ S, t.cost p.2 := by
  classical
  let E := t.debitEvent U i x S
  by_cases hE : E.Nonempty
  · obtain ⟨w,hw⟩ := hE
    obtain ⟨a,ha,hax⟩ := hw.1
    let g : Option ↥S → Site := fun j => j.elim x (fun p => p.val.1)
    let n : Option ↥S → ℕ := fun j => j.elim i (fun p => p.val.2)
    have hdiff (p : ↥S) : x ≠ p.val.1 := by
      intro he
      obtain ⟨b,_,hb,hz⟩ := hw.2 p p.property
      have hab := t.cellDraw_injective w.1 (hax.trans (he.trans hb.symm))
      have ha' := ((t.mem_active w.1).mp ha).2
      rw [hab,hz] at ha'
      exact (not_le_of_gt (hS p p.property)) ha'
    have hg : Function.Injective g := by
      intro j k he
      cases j with
      | none =>
        cases k with
        | none => rfl
        | some k => exact (hdiff k he).elim
      | some j =>
        cases k with
        | none => exact (hdiff j he.symm).elim
        | some k =>
          obtain ⟨b,_,hb,hz⟩ := hw.2 j j.property
          obtain ⟨c,_,hc,hwz⟩ := hw.2 k k.property
          have hbc := t.cellDraw_injective w.1 (hb.trans (he.trans hc.symm))
          exact congrArg some (Subtype.ext (Prod.ext he (hz.symm.trans (hbc.symm ▸ hwz))))
    have hn (j : Option ↥S) : n j ≤ t.f := by
      cases j with
      | none => exact hi
      | some j => exact (hS j j.property).le.trans hi
    have hsub : E ⊆ {w | ∀ j : Option ↥S,
        ∃ b : ↥(t.B U), (w.1.2 b).val = g j ∧ b ∈ t.alive (n j) w.2} := by
      intro w hw j
      cases j with
      | none =>
        obtain ⟨a,ha,hax⟩ := hw.1
        exact ⟨a,hax,(t.mem_alive a w.2).mpr ((t.mem_active w.1).mp ha).2⟩
      | some j =>
        obtain ⟨b,_,hb,hz⟩ := hw.2 j j.property
        exact ⟨b,hb,(t.mem_alive b w.2).mpr hz.ge⟩
    refine (measureReal_mono hsub).trans ?_
    rw [← prod_attach S, ← univ_eq_attach]
    simpa only [Fintype.prod_option, n, Option.elim_none, Option.elim_some] using t.prescribed hg n hn U
  · change (t.plans U).real E ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp hE,measureReal_empty]
    exact mul_nonneg (t.cost_pos i).le (prod_nonneg fun _ _ => (t.cost_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
