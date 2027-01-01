module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Substitute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Step.Stage

/-! An arbitrary target cube with positive clearance supports every intermediate stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Slot (Mass Room)
open Initial.Place (Invariant)
open Report (Step Active Mode)
open Placement (Layout)
open Local (multiply)
open Initial.Step (stage level mask)
open MvPowerSeries
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u v b γ Δ σ : ℝ} {n m : ℕ} {η : Wide}
    {P : Probes n F u} {Q : Probes n F v} {R : Family → Jet ℂ n}
    (S : Step F u Δ σ m A Θ) (H : Report.Region S.grading u v S.r b)
    (s : Active m S.r) (j : Fin s.val.card → Mode A)
local notation "I" => Fin s.val.card
local notation "E" => (A → Mass F u)

def stageAt (w : Finset I) := H.layout s.val (mem_powerset.mp s.property) (mask S s j w)

def baseAt := H.layout s.val (mem_powerset.mp s.property) (fun _ => false)

def topAt := H.layout s.val (mem_powerset.mp s.property) (fun i => Report.grow (j i))

theorem same {t : ℕ} {L T : Layout F u v t}
    (hc : L.center = T.center) (hs : L.scale = T.scale) : L = T := by
  cases L
  cases T
  cases hc
  cases hs
  rfl

theorem first_stage : stageAt S H s j ∅ = baseAt S H s := by
  have e := congrArg Layout.scale (Initial.Step.empty_stage S s j)
  exact same rfl e

theorem last_stage : stageAt S H s j univ = topAt S H s j := by
  have e := congrArg Layout.scale (Initial.Step.all_stage S s j)
  exact same rfl e

variable {w : Finset (Fin s.val.card)} {i : Fin s.val.card}

theorem stage_zero (hi : i ∉ w) (hz : level S s j (Insert.insert i w) i = 0) :
    stageAt S H s j (Insert.insert i w) = stageAt S H s j w := by
  have e := congrArg Layout.scale (Initial.Step.trivial_stage S s j hi hz)
  exact same rfl e

theorem stage_align (hi : i ∉ w) :
    Aligned (stageAt S H s j (Insert.insert i w)) (stageAt S H s j w) i
      (level S s j (Insert.insert i w) i) := by
  have h := Initial.Step.aligned S s j hi
  exact ⟨rfl,h.other,h.scale_eq⟩

theorem stage_open (hb : 1 < b) (hz : level S s j w i ≠ 0) :
    Open (stageAt S H s j w) i := by
  have hi := (Report.Region.scale s.val (mask S s j w) S.grading i).property
  refine ⟨(add_lt_add_right (lt_mul_of_one_lt_right hi hb) _).trans_le
    (H.boundary s.val (mem_powerset.mp s.property) (mask S s j w) i),?_⟩
  intro l hl
  exact (add_le_add (le_mul_of_one_le_left hi.le hb.le) le_rfl).trans
    (H.clearance s.val (mask S s j w) hl hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
