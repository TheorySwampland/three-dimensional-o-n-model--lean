module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Opening.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Reading

/-! The cap integral follows exactly the component carrying the lower test, with the same aperture and density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Opening

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (slot_eq markSet mem_markSet pair_mark)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open QFTInfra.Foundation (Point)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {u r K : ℝ}
    {X U : Finset Site} {w z v : Flow.Family} {n k m l : ℕ} {i j : Item}
open Transfer.Shell (Root)
open Occurrence (number position index)
open Room (Cut cut_at)
variable {a : Wide} {p p' : Root} {s : Flow.Sphere} {b : Transfer.Pair F}

namespace Common

variable (H : Common F u r X U v p p')
include H

open Seam.Opposite (density response)
variable {W P Q : Values} {C : ℝ}

theorem opposite (ht : Room.Ample F T K) (hs : Contact.Setup F T u)
    (hW : Diamond.Natural F u r U W) (hQ : Diamond.Natural F u r U Q)
    (hL : Diamond.Linked F u r X U v C P Q)
    (b : Transfer.Pair F) (d : Transfer.Vector F) (A : Transfer.Dual F) (L : Table.Map ℕ) :
    response F T b W Q d A L p' = C * response F T b W P d A L p := by
  rw [response,response,H.scalar hs.templates b hW,mul_left_comm C]
  refine congrArg (W (Seam.inner F b p) * ·) ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have hd := H.domain T b y
  by_cases hy : (p,y) ∈ Seam.Opposite.domain F T b
  · have R := Seam.Opposite.input ht hs H.small H.old hy
    have S := Seam.Opposite.input ht hs H.full H.new (hd.mpr hy)
    rw [H.shared] at S
    have he := hL.localValue_eq hs H.remote H.part hW hQ d A L R S (H.lower b)
    simp only [Seam.Opposite.density,Set.indicator_of_mem hy,Set.indicator_of_mem (hd.mpr hy)]
    rw [H.shared,he,mul_left_comm]
  simp only [Seam.Opposite.density,Set.indicator_of_notMem hy,Set.indicator_of_notMem (mt hd.mp hy),
    zero_mul,mul_zero]

end Common

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Opening
end
