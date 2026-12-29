module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.History.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Erasure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Exchange

/-! Evaluate the partially processed plan on its true records and
actual answers. Only the parent being visited can affect this update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Geometry (location)
open Stress.Fixed.Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2

variable {b : Length.Band} {R : ℕ} {N : ℝ} (t : Grid (XY.freeState b) R N)
    {U : Finset Site} (ω : t.Ω U) {z : t.Stops U} {S : Finset ↥(t.B U)}
    {i : ℕ} {a : ↥(t.B U)}

def benefitOf (f : Ω → ℝ) : t.Reading U :=
  fun ω i S z => t.benefitAt f (t.exactAt ω i S z) (t.issued ω i S z)

theorem benefit_start (f : Ω → ℝ) (z : t.Stops U) :
    t.benefitOf f ω 0 ∅ z = Energy.benefit (XY.freeState b).toMeasure (t.A U ω) f := by
  rw [benefitOf,exact_zero,issued_empty,prior,benefit_empty]

theorem benefit_next (f : Ω → ℝ) (i : ℕ) (z : t.Stops U) :
    t.benefitOf f ω i (t.selected ω) z = t.benefitOf f ω (i+1) ∅ z := by
  simp only [benefitOf,t.exact_done,t.issued_done]

theorem benefit_final (f : Ω → ℝ) (hz : ¬ (t.active ω t.f z).Nonempty) :
    t.benefitOf f ω t.f ∅ z = t.benefitAt f ∅ (t.prior ω z t.f) := by
  rw [benefitOf,issued_empty,exact_empty,not_nonempty_iff_eq_empty.mp hz,biUnion_empty]

theorem issued_external (hi : i < t.f) {o : Site} {p : Site × ℕ}
    (hp : p ∈ Record.outside t o i (t.issued ω i S z)) (j : Fin 2) :
    DependsOn (fun σ => t.θ * t.pilot p σ j) (↑(t.parent o i) : Set Site)ᶜ := by
  obtain ⟨hp,hout⟩ := (Record.mem_outside t).mp hp
  obtain ⟨hage,a,ha,he,_⟩ := t.issued_origin ω hp
  have hd := t.parent_disjoint_of_not_mem hage hout
  have hu : neighborhood (move p.1 (box (2*t.length p.2))) ⊆ t.parent p.1 p.2 := by
    rw [he]
    exact t.trial_neighborhood (hage.trans_lt hi) ω ha
  exact (t.pilot_local p.1 (hage.trans_lt hi) j).mono fun _ hx => disjoint_left.mp hd (hu hx)

theorem debit_update (hz : i ≤ (z a).val) {j : t.StopIndex} (hj : i ≤ j.val) (K : ℝ) :
    t.debit K ω i a (Function.update z a j) = t.debit K ω i a z := by
  rw [debit,debit,t.active_update ω hz hj,t.prior_congr ω (t.alive_update z a hz hj)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
