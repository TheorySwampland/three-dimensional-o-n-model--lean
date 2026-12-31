module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Terminal

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Scale

/-! The finite screens for a fixed layout suffice for both the graded and
terminal tests of the same private history. Only then is the limit taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset Filter Reference Carrier
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent combine group)
open Carrier.Balance (batch weave tape tape_mean)
open scoped Classical Topology

variable {B : Type} [Fintype B] {m i k N : ℕ}

open Meet.Taylor (table)
open Carrier.Balance (Image attach_mean)
open Joining.Projection (historyLaw costAt)
open Recovery.Layer.Band.Tree (child)
open History (Stage)

namespace Private

variable {D U : Type} [Fintype U] {r n R R' j L₀ : ℕ} {d E : ℝ}
    {e : Experiment B m}

variable {ι : Type} {l : Filter ι} {E₀ : ι → Experiment B m}
    {v : ∀ j, Frame (E₀ j) D U r} {K : Word D r → Law U}
    [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
    {p : Letters D} {hp : ∀ S x, 0 < entries p S x}

variable {b : U → B} {s : List (Stage (Word D r × U))}

structure Guarded (l : Filter ι) (v : ∀ j, Frame (E₀ j) D U r)
    (b : U → B) (s : List (Stage (Word D r × U))) (j L₀ : ℕ) (d E : ℝ) : Prop where
  grade : ∀ L R : ℕ, 1 ≤ R → max 1 L₀ ≤ L → L ≤ R →
    ∀ t (u : Draw.Task s.length R), u.2.val ∈ box (3*R+2*L) →
      ∀ᶠ z in l, Deep (E₀ z).mass ((v z).stage b s j t u) u.2.val 0 L (costAt d E L)
  last : ∀ {w n : ℕ}, 3*w ≤ 2*n → 4 ≤ n → L₀ ≤ n →
    ∀ᶠ z in l, Deep (E₀ z).mass ((v z).terminal b) 0 w n (costAt d E n)

theorem Aligned.terminal [l.NeBot] (a : Aligned l v hp K) (b : U → B)
    {w : ℕ} (hn : n ≤ N)
    (h : ∀ᶠ z in l, Deep (E₀ z).mass ((v z).terminal b) 0 w n E) :
    Deep (historyLaw hp K N).mass (Joining.Shield.coarse (b ∘ Prod.snd)) 0 w n E := by
  refine band_limit (a.history N) ?_
  filter_upwards [h] with z hz
  exact ⟨_,hz,(v z).terminal_band b hn⟩

theorem Aligned.final [l.NeBot] (a : Aligned l v hp K)
    (g : Guarded l v b s j L₀ d E) :
    Joining.Derivative.Final hp K b L₀ d E :=
  fun hw hn hl hN => a.terminal b hN (g.last hw hn hl)

theorem Aligned.inspected [l.NeBot] (a : Aligned l v hp K)
    (g : Guarded l v b s j L₀ d E) :
    Joining.Projection.Inspected hp K b s j L₀ d E := by
  constructor
  · intro L R hR hl hr t u hu
    refine band_limit (a.joint (Tile.contain r hR)) ?_
    filter_upwards [g.grade L R hR hl hr t u hu] with z hz
    exact ⟨_,hz,(v z).stage_band b s (Tile.contain r hR) K j t u hr hu⟩
  intro w n N hn hw hl
  exact a.terminal b ((Nat.sub_le n 4).trans hn) (g.last (by omega) (by omega) hl)

end Private

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
