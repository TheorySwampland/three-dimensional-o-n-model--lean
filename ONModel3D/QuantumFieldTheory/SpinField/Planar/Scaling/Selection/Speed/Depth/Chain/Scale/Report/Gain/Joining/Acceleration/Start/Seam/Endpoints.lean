module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Applied
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Drive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Drift

/-! Insert the two endpoint corrections and the change of unit at the exterior template legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

namespace Actual
set_option maxHeartbeats 700000

open Transfer (Values)
open Transfer.RealArc
open Start.Contact (Setup raw drive)

variable {G : Frame κ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Local.Repricing F G c a₀ o g x y)

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} (Z : F.Solvable ι T d o W)
    (v : ℝ → Fin d → ℝ) (h : Ample G T K) (hs : Setup G T u)
    (hK : 0 ≤ K) (hc : 1 ≤ c) (hv : AnalyticAt ℝ v 0)
    (B : Pair G) (l : Tip.Leg G B)

open Start.Contact (Key)

def endpoint (k : Key G d) : Reading :=
  fun t p V => raw F o a₀ x t (inner G B p) *
    Tip.response T k.1 k.2 (drive Z.motor e v k t) V (Tip.location B l p)

include hs hc hv in
theorem endpoint_realizes (k : Key G d) :
    Realizes G u r a₀ c (endpoint e Z v B l k) := by
  let D := fun t => Tip.correction T k.1 c k.2 (drive Z.motor e v k t)
  refine ⟨fun t => Tip.touched B l a₀ c (Transfer.RealArc.sample G g a₀ y t) (D t),
    Tip.touched_analytic B l a₀ c (sample_analytic e)
      (Tip.correction_analytic T k.1 c k.2 (Start.Contact.drive_analytic Z.motor e v hv k)),
    fun t => Tip.touched_law hs B l c _ (Tip.correction_law hs k.1 hc k.2 _),?_⟩
  unfold Represents
  filter_upwards [sample_value e] with t ht X p hw hm ha f V hf
  have hi := (support hs.fit hw hm hs.templates B).2
  exact Tip.touched_value hs hw hm ha B l ht
    (Tip.correction_value (p := Tip.location B l p) hs hi (Tip.point B l p) k.1 hc k.2 _ hf)

def unitTerm (a₀ : Wide) (x : ℝ → Table.Map F.Tone) (B : Pair G) : Reading :=
  fun t p V => ((Motor.word G false B.2).size * drift Z.motor a₀ x v t) *
    fixed a₀ x o B t p V

include e hs hv in
theorem unit_realizes :
    Realizes G u r a₀ c (unitTerm Z v a₀ x B) :=
  (fixed_realizes e hs B).scale
    ((analyticAt_const (v := ((Motor.word G false B.2).size:ℝ))).mul
      (drift_analytic e Z.motor hv))

end Actual

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
