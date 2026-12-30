module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint

/-! The two marginals of a corrected joint table are computed with
the same positive channel. Its active subcell may vary by level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group grid)
open Meet.Reading (project)
open Critical.Cut (box_subset)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical

namespace Tile

variable {A B U Θ : Type} {m r n R R' : ℕ}

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype U]
    {p : Letters A} {h : combine r m ≤ n}

open Meet.Taylor (table)

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Terminal (rule support)

variable [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {q : Letters B} {K : Word A m → Law U} {b : U → B}

/-- Motion from a fine law to its reported law on each whole box. -/
def Reports (hp : ∀ S y, 0 < entries p S y) (hq : ∀ S y, 0 < entries q S y)
    (H : Word A m → Law B) : Prop :=
  ∀ r : ℕ, (blockTable p hp m r).bind (batch H) = table q hq (box r)

omit [Fintype U] in
theorem of_push {L : Channel (width m) A} (hc : Meet.Mixing.Interior L)
    {p' : Letters A} (he : L.push p = p') (hp : ∀ S y, 0 < entries p S y)
    (hq : ∀ S y, 0 < entries p' S y) : Reports hp hq (rule hc 0) := by
  subst p'
  intro r
  ext y
  rw [Law.bind_mass,← (block_image p hp m r).mean]
  change _ = entries (L.push p) (box r) y
  rw [L.update]
  exact Trace.entries_project p (support hc r) (fun z => (L.block (box r) z).mass y)

theorem coarse (h : combine r m ≤ n) {H : Word A m → Law B}
    {hp : ∀ S y, 0 < entries p S y} {hq : ∀ S y, 0 < entries q S y}
    (hr : Reports hp hq H)
    (hK : ∀ x (g : B → ℝ), (K x).mean (g ∘ b) = (H x).mean g) :
    Image (experiment h hp K) (table q hq (box r))
      (fun x => lastWord b (record h x).1) := by
  rw [← hr r]
  have ht := terminal_image (J := K) (b := b) (H := H) (V := box r) hK (blockTable p hp m r)
  refine Image.of_mean fun g => ?_
  exact ((both h hp K).mean (fun y => g (lastWord b y))).trans (ht.mean g)

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
