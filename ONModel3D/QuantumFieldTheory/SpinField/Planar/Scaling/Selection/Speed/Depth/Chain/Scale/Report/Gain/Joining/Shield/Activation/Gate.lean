module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Integrated

/-! Gate a positional insertion by any measurable test of the old
graph and the insertion point. Cutting the integration domain
does not change the density estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Acceleration.Start (cost_nonneg)

variable {κ I Z : Type} [Fintype I] [Fintype Z] [DecidableEq I]
    {F : Frame κ} {η θ : Wide} {u r B C : ℝ} {X : Finset Site}

open Acceleration.Start.Local
open Network.Volume

variable {b : ℝ}

structure Gate (I : Type) (F : Frame κ) (u r : ℝ) (X : Finset Site) where
  pick : Finset I → Fiber F u r X → Space → Option I
  measured : ∀ S i, MeasurableSet {p : Fiber F u r X × Space | pick S p.1 p.2 = i}

namespace Gate

variable (G : Gate I F u r X) (P : Image F u r X b C)
    (S : Finset I) (i : Option I)

def cell : Image F u r X b C where
  action := P.action
  weight w z := if G.pick S w z = i then P.weight w z else 0
  measurable_action := P.measurable_action
  measurable_weight := Measurable.ite (G.measured S i) P.measurable_weight measurable_const
  pos := P.pos
  small := P.small
  lower := P.lower
  nonneg := P.nonneg
  major w z := by
    split
    · exact P.major w z
    rw [abs_zero]
    exact (abs_nonneg _).trans (P.major w z)
  support w z hz hn := P.support w z hz (by
    intro he
    exact hn (by simp [he]))

omit [Fintype I] in
theorem eval (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((G.cell P S i).run w) f =
      ∫ z in region r X, if G.pick S w z = i then P.weight w z * f (P.result w z) else 0 := by
  rw [Image.eval]
  simp only [cell,Image.result,ite_mul,zero_mul]

omit [Fintype I] in
theorem point (P : I → Image F u r X b C) (S M : Finset I)
    (w : Fiber F u r X) (z : Space) (hb : 0 < b) (hC : 0 ≤ C) :
    ∑ i ∈ M, |(G.cell (P i) S (some i)).weight w z| ≤ inverse b w.val z * C := by
  by_cases h : ∃ i ∈ M, G.pick S w z = some i
  · obtain ⟨i,hi,he⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · exact (G.cell (P i) S _).major w z
    intro j _ hj
    simp [cell,he,hj.symm]
  have hh : ∀ i ∈ M, G.pick S w z ≠ some i := fun i hi he => h ⟨i,hi,he⟩
  rw [sum_eq_zero (fun i hi => by simp only [cell,ite_eq_right (hh i hi),abs_zero])]
  exact mul_nonneg (inverse_nonneg hb _ _) hC

end Gate

end Activation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
