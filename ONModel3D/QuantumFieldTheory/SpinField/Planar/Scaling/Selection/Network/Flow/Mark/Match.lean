module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Pairing

/-! The four individual diagram identities give exactly the sampled record, with every power of the radius and inverse pairing in its original position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Slot
open scoped Classical

variable {κ ι J : Type} [Fintype ι] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {x : (ι → ℝ) → Table.Map F.Tone}

variable (a : Atom ι F u) (h : Room F u η γ) (p : Placement F u)
    (o : F.Tables)

open Filter
open scoped Topology

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (t : Trace ι J) {N : Tuning κ} (hp : F.Paid N F.bound)
    (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width) (O : Family)
    {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)} {hd : ∀ y, gram F L (D y) = y}

set_option maxHeartbeats 900000 in
include hp hx hx₀ in
theorem Atom.record {U : Local F u → Space J} {V : Space J →ₗ[J] J}
    (g : Linked L p (panel F L D hd) (t.diagram o η x) U O V) :
    t.extract (a.loop h p o x O) =
      ((panel F L D hd).weighted (algebraMap ℝ J γ)).record (a.openState t U) V := by
  let b := panel F L D hd
  refine Record.ext ?_ ?_ ?_ ?_ ?_ ?_
  · exact vector_ext fun j => funext fun i =>
      a.gram_entry h p o t hp hx hx₀ O g.bridge i j
  · funext n
    apply vector_ext
    intro j
    rw [Chain.weighted_step]
    exact funext fun i => a.step_entry h p o t hp hx hx₀ O g.bridge n i j
  · funext n i
    rw [a.source h p o t hx O,Chain.weighted_source]
    change _ = _ * row F L i (b.marked n (a.openState t U))
    rw [row_apply]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
    exact congrArg (_ * ·) ((g.high j).finite a t (n+1))
  · exact (a.base h p o t hx O).trans (g.observation.finite a t 0)
  · funext n
    rw [a.direct h p o t hx O,Chain.weighted_direct]
    exact congrArg (_ * ·) (g.observation.finite a t (n+1))
  funext n
  apply vector_ext
  intro j
  rw [a.edge h p o t hx O,Chain.weighted_edge,g.observation.finite,open_template p t g.low]
  change _ = _ * V (b.marked n (fill (column F J) (Pi.single j 1)))
  rw [fill_single]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
