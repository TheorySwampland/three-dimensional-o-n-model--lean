module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Opening.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Reprice

/-! On the inner half of a seam the actual motor is evaluated on the common part of the two diagrams. Only the lower factor sees the remaining exterior. -/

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

variable (hA : Intrinsic.Aligned F G)
    (hM : Intrinsic.Material s.motor (Contact.raw F o a₀ x t))
include hA hM

theorem interior (b : Transfer.Pair G) (i : Fin F.ends.count) (j : Fin d) :
    Seam.Actual.inside s a₀ x i j b t p' Q = C * Seam.Actual.inside s a₀ x i j b t p P := by
  have hs₁ := Seam.pane (p := p) hM.fit (hA.reverse.carrier H.small) H.old true
  have hs₂ := Seam.pane (p := p') hM.fit (hA.reverse.carrier H.full) H.new true
  have hh := H.same_half hA.ratio.symm
  have hv := hM.same (a := Seam.half F true p') (b := Seam.half F true p)
    hs₂ hs₁ hh.1 hh.2 i j
  rw [Seam.Actual.inside,Seam.Actual.inside,hv,H.test hs hL b,mul_left_comm]

variable (e : Acceleration.Start.Local.Repricing F G c a₀ o g x y)
    (v : ℝ → Fin d → ℝ) (h : Ample G T K)
    (ha : p'.1 = p.1) (hQ : Diamond.Natural G u r U Q)

include h ha hQ

theorem total :
    Seam.Actual.all e s v t p' Q = C * Seam.Actual.all e s v t p P := by
  have hW : Diamond.Natural G u r U (Contact.raw F o a₀ x t) :=
    (hA.transfer hM.identical).local
  rw [Seam.Actual.all,Seam.Actual.all,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Seam.Actual.term,Seam.Actual.term,mul_add C,H.base hs hL hW b,
    H.exterior hs hL hW e s v h ha hQ b]
  refine congrArg₂ (· + ·) ?_ (mul_left_comm ..)
  rw [mul_left_comm C,mul_add C,mul_sum]
  refine congrArg (_ * ·) (congrArg₂ (· + ·) rfl (sum_congr rfl fun j _ => ?_))
  rw [H.interior hs hL hA hM b _ j,mul_left_comm]

end Common

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Opening
end
