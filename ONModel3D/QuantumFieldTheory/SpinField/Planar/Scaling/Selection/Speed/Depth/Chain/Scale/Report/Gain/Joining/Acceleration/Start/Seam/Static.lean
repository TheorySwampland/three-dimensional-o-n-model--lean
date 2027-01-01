module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Product

/-! Obtain both closed observations without extending a test off its marked support. -/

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

open Transfer (Normal Scalar Reads Values)

def scalar (F : Frame κ) (b : Pair F) : Table.Map Flow.Family →L[ℝ] Table.Map Root :=
  N.pre (inner F b) (measurable_inner ..)

def observe (F : Frame κ) (b : Pair F) : Operator :=
  N.pre (outer F b) (measurable_outer ..)

theorem observe_normal (F : Frame κ) (b : Pair F) : Normal (observe F b) :=
  Transfer.normal_pre (measurable_outer ..)

variable (hf : Fit F) (hp : Slot.Placement F (1/3)) (hw : Carrier F u r X p.2.2)
    (hm : IsMark p.2.2 p.2.1)
    {z f : Table.Map Flow.Family} {V W : Values}

include hf hp hw hm

theorem scalar_read (b : Pair F) (hz : Scalar F a₀ z c W) :
    Transfer.price F true a₀ (word F b false p) * scalar F b z p =
      Transfer.amount c (inner F b p) * W (inner F b p) := by
  have hi := (support hf hw hm hp b).1
  rw [scalar,N.pre_apply]
  exact hz _ ⟨hi.1,hi.2.1⟩

theorem observe_read (b : Pair F) (hv : Reads F u r X false p.1 f c V) :
    Transfer.price F false p.1 (outer F b p) * observe F b f p =
      Transfer.amount c (outer F b p) * V (outer F b p) := by
  rw [observe,N.pre_apply]
  exact hv _ (support hf hw hm hp b).2

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
