module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover.Table

/-! Project the full disclosure list one letter at a time. The
last link keeps the enlarged annulus used by calibration. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover

open Finset Reference
open Carrier.Tier (Route)
open Carrier.Balance (tape front_image)
open History (Stage)
open Recovery.Letter (Word)
open Joining.Projection (historyLaw)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A F U : Type}
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {K : F → Law U} {r : Route A F} {s : List (Stage (F × U))}
    {L₀ : ℕ} {d E : ℝ}

theorem Canonical.approximated (hc : Canonical A r K s) (hd : 0 < d)
    {p : Letters F} (hp : Trace.Strict p)
    (h : ∀ V, Inside s L₀ d E V (tape (table p hp V) K).mass) :
    Approximated d (price L₀ d E) r p := by
  induction hc with
  | @last F _ _ _ _ K =>
    intro z q hz
    refine (terminal K).attained hd (hz.strict hp) (List.mem_singleton_self _)
      (table p hp) ?_ h
    intro V g
    rw [hz.both]
    rfl
  | @next F C U _ _ _ _ _ _ _ _ _ _ _ _ K r J s _ ih =>
    intro z q hz
    have ht : Shield.Attained z d (price L₀ d E) := by
      refine (step K J).attained hd (hz.strict hp) (List.mem_cons_self)
        (table p hp) ?_ h
      intro V g
      rw [hz.both]
      exact (front_image (table p hp V) K J).mean g
    exact ⟨fun hw hn hv => ht (by omega) hn hv,
      ih (hz.next_strict hp) (fun V => tail hp J hz V (h V))⟩

variable {m : ℕ} {J : Word A m → Law U} {ρ : Route A (Word A m)}
    {s' : List (Stage (Word A m × U))}

theorem Canonical.covers (hc : Canonical A ρ J s') (hd : 0 < d)
    {q : Letters A} (hq : Trace.Strict q)
    (h : ∀ N, Inside s' L₀ d E (box N) (historyLaw hq J N).mass) :
    Passage.covers ρ q d (price L₀ d E) := by
  intro p hp
  refine hc.approximated hd (hp.strict hq) (restrict (hp.strict hq) J ?_)
  intro N
  rw [← block hp hq]
  exact h N

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover
end
