module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Complete
import Mathlib.Tactic.Linarith

/-! Each place of the actual assembly selects one ready request or a
valid inverse. Transfer both estimates with a common threshold in the
order, even as the number of places grows. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Filter Meet Network
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Suitable)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {ε M H c : ℝ} {a : ℕ → ℝ} {B D : ℕ} {l : Filter ℕ}
    {U : Supply F a B} {V : GatesAt F a B}

local notation "L" => comap (GateRequest.time (F := F) (b := b) (ε := ε) (a := a) (B := B) (D := D)) l
local notation "R" => comap (Request.time (F := F) (ε := ε) (a := a) (B := B) (D := D)) l

set_option maxHeartbeats 900000 in
theorem splice (β : ℝ) (ha : PositiveScale l a)
    (hv : ∀ᶠ q : Label F.size a B in comap Label.time l, Valid b q.tone ε (depth a D q.time))
    (ht : Graph.Transfer R (a ∘ Request.time) (Request.value U) H c D)
    (hg : Graph.Transfer L (a ∘ GateRequest.time) (GateRequest.value U V M) (H+1+1) c D) :
    let S := fun q : Label F.size a B => assemble b.base b.inner b.outer β q.tone (completed b U V M q)
    Graph.Transfer (comap (Graph.Place.time (S := S)) (comap Label.time l))
      (fun q => a q.time.time) Graph.Place.value (H+1+1) c D := by
  have hr : PositiveScale R (a ∘ Request.time) :=
    ⟨tendsto_comap.eventually ha.pos,ha.zero.comp tendsto_comap⟩
  apply (ht.mono hr (show H ≤ H+1+1 by linarith) le_rfl).join_by hg
  intro P h₁ h₂
  have hs := (eventually_comap.mp h₁).and (eventually_comap.mp h₂)
  filter_upwards [tendsto_comap.eventually (hv.and (tendsto_comap.eventually hs))] with v he
  have hslot (z : Slot v.time.tone)
      (hz : Suitable ε b.base b.inner b.outer v.time.tone (depth a D v.time.time) z) :
      P (a v.time.time) (completed b U V M v.time z) := by
    rcases z with w | ⟨i,n,x,y⟩
    · exact he.2.1 ⟨v.time,w,hz⟩ rfl
    exact he.2.2 ⟨v.time,i,n,x,y,hz.1,hz.2⟩ rfl
  exact hslot _ (he.1 v.piece _ ((code b v.time.tone).item_mem v.piece v.slot.val))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
