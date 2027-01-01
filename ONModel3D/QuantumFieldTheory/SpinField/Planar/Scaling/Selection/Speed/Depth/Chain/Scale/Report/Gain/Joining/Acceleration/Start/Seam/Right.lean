module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Left
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Entry

/-! Both static interior samples and interior template derivatives are independent of the exterior width. -/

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

open Calibration.High

variable {ι : Type} [Nonempty κ] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {o : F.Tables} {d : ℕ} {W : Transfer.Values} (g : Grade.Gain F o)
    (Z : F.Solvable ι T d o W) (hf : Fit F) (i : Fin F.ends.count) (j : Fin d)
    {ξ : ℝ → Table.Map F.Tone}

omit [Nonempty κ] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem invariant_scalar (F : Frame κ) (b : Pair F) (z : Table.Map Flow.Family) :
    Invariant (scalar F b z) :=
  fun _ _ _ _ => rfl

theorem invariant_high (a₀ : Wide) (ξ : ℝ → Table.Map F.Tone) (t : ℝ) :
    Invariant (high g Z i j hf a₀ ξ t) :=
  fun _ _ _ _ => rfl

theorem inner_law {G : Frame κ} (hs : Start.Contact.Setup G T u) (b : Pair G)
    (a₀ : Wide) (ξ : ℝ → Table.Map F.Tone) (t : ℝ) :
    Law G u r a₀ (combine G b true a₀ g.a (high g Z i j hf a₀ ξ t) (observe G b)) :=
  product_law hs (invariant_high g Z hf i j a₀ ξ t) (observe_normal G b) (observe_law hs b) true g.a

omit [Nonempty κ] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem static_law (hs : Start.Contact.Setup F T u) (b : Pair F) (a₀ : Wide) (c : ℝ)
    (z : Table.Map Flow.Family) :
    Law F u r a₀ (combine F b false a₀ c (scalar F b z) (observe F b)) :=
  product_law hs (invariant_scalar F b z) (observe_normal F b) (observe_law hs b) false c

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
