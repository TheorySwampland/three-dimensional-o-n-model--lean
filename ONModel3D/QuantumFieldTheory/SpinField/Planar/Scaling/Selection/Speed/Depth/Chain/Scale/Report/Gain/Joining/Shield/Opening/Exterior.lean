module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Opening.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Opening.Opposite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Link

/-! Reassemble the lower half of a single marked seam. The template, drift, opposite volume and every endpoint all carry the same remote factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Opening

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open Finset
open scoped NNReal Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}


open Network.Flow.Mark.Tree (nodes)
open Transfer.Shell (Root)
open Transfer.RealArc
open Seam.Actual (fixed outside inside unitTerm endpoint halo all)

variable {X U : Finset Site} {o' : Flow.Family} {p p' : Root}
  {P Q : Values} {C : ℝ}

namespace Common

variable (H : Common G u r X U o' p p')
    (hs : Acceleration.Start.Contact.Setup G T u)
    (hL : Diamond.Linked G u r X U o' C P Q)
include H hs hL

set_option maxHeartbeats 1000000

variable (hW : Diamond.Natural G u r U (Contact.raw F o a₀ x t))
include hW

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem base (b : Transfer.Pair G) :
    Seam.Actual.fixed a₀ x o b t p' Q = C * Seam.Actual.fixed a₀ x o b t p P := by
  rw [Seam.Actual.fixed,Seam.Actual.fixed,H.scalar hs.templates b hW,H.test hs hL b,mul_left_comm]

variable (e : Acceleration.Start.Local.Repricing F G c a₀ o g x y) (s : F.Solvable ι T d o W)
    (v : ℝ → Fin d → ℝ) (h : Ample G T K)
    (ha : p'.1 = p.1) (hQ : Diamond.Natural G u r U Q)

include h ha hQ

theorem exterior (b : Transfer.Pair G) :
    outside e s v b t p' Q = C * outside e s v b t p P := by
  rw [outside,outside,mul_add,mul_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact H.opposite h hs hW hQ hL b _ _ _
  · rw [unitTerm,unitTerm,H.base hs hL hW b,mul_left_comm]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Seam.Actual.halo,Seam.Actual.halo,H.scalar hs.templates b hW,
      H.halo hs hL h ha hW hQ b i,mul_left_comm]
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Seam.Actual.endpoint,Seam.Actual.endpoint,H.scalar hs.templates b hW,
    H.endpoint hs hL b i,mul_left_comm]

end Common

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Opening
end
