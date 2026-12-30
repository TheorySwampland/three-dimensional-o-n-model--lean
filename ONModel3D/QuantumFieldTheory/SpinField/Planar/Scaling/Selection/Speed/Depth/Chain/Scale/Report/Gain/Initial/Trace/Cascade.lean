module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Price
import Mathlib.Tactic.Ring

/-! Read a cascade backwards, charging its length times the cell count. The inner guard is split into one collar per channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2

def Price.scheme (w : Price) (allow : Pair → Pair → Prop) : Scheme :=
  ⟨allow,w.tolerance,w.level⟩

variable {ν : ProbabilityMeasure Ω} {F B : Type}
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {p p' : Letters F} {q q' : Letters B} {T S : Finset Site}
    {w : Price} {allow : Pair → Pair → Prop} {M : Pair} {N D k : ℕ} {η c : ℝ}

theorem Safe.pass {K : F → Law B} {z z' : Letters (F × B)}
    (a : Safe ν w F B) (hp : Strict p) (hp' : Strict p')
    (l : Step ν K p z q w.h w.cost) (r : Step ν K p' z' q' w.h w.cost)
    (hm : Permits (w.scheme allow) M) (hM : M.moment 2 ≤ w.drift) (hn : Near M p p' w.h)
    (hg : Buffered T S w.h) (hS : S.card ≤ D) (hD : (D:ℝ) ≤ w.cap)
    (hc : Built (w.scheme allow) (data q q' S) N k c) :
    Built (w.scheme allow) (data p p' T) (N+D) (k+w.k) (c+w.exceptional) := by
  have hnear : Near M z z' w.h := fun i => (hn i).trans (l.link.read r.link _)
  have hs := a.crowd l.physical r.physical hM hnear hg ((Nat.cast_le.mpr hS).trans hD)
  have hx := exchange hm hn hp hp' l.link r.link (l.bound a.one) (r.bound a.one) hg hs hc
  exact hx.weaken (Nat.add_le_add_left ((card_le_card hg.subset).trans hS) _) le_rfl le_rfl

set_option maxHeartbeats 600000 in
theorem cascade (r : Route B F) (hs : Screening ν η w.h w.cost) (ha : Paid ν w r)
    (hp : Strict p) (hp' : Strict p') (l : Source ν r η p q) (l' : Source ν r η p' q')
    (hm : Permits (w.scheme allow) M) (hM : M.moment 2 ≤ w.drift) (hn : Near M p p' w.h)
    (hg : Buffered T S (r.length*w.h)) (hS : S.card ≤ D) (hD : (D:ℝ) ≤ w.cap)
    (hc : Built (w.scheme allow) (data q q' S) N k c) :
    Built (w.scheme allow) (data p p' T) (N+r.length*D) (k+r.length*w.k)
      (c+r.length*w.exceptional) := by
  induction r generalizing T with
  | @last A _ _ _ _ K =>
    obtain ⟨z,hz⟩ := l.last hs hp
    obtain ⟨z',hz'⟩ := l'.last hs hp'
    change Safe ν w A B at ha
    simp only [Route.length,one_mul,Nat.cast_one] at hg ⊢
    exact ha.pass hp hp' hz hz' hm hM hn hg hS hD hc
  | @next A C _ _ _ _ _ _ _ _ K r ih =>
    obtain ⟨z,x,hz,hx⟩ := l.next hs hp
    obtain ⟨z',x',hz',hx'⟩ := l'.next hs hp'
    change Safe ν w A C ∧ Paid ν w r at ha
    rw [Route.length,Nat.succ_mul] at hg
    obtain ⟨U,hU,hg'⟩ := hg.split
    have hu := ih ha.2 (hz.link.next_strict hp) (hz'.link.next_strict hp') hx hx'
      (hz.link.near hz'.link hn) hg'
    have hb := ha.1.pass hp hp' hz hz' hm hM hn hU ((card_le_card hg'.subset).trans hS) hD hu
    simpa only [Route.length,Nat.succ_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]
      using hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
