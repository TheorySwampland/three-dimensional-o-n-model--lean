module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Reading

/-! Width transport for the opposite-side integral follows from its physical value. No change of integration domain is needed. -/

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

namespace Opposite

open Start.Passage (edge edgeUnit edge_input edge_price edgeMass edge_mass edgeMass_pos edgeCost edgeCost_pos)
open Transfer (Normal Map Place Kernel)
open Start.Contact (Setup)
variable {y : Point 2}

open Transfer (Scalar Reads evaluate evaluate_eq)

theorem law (h : Ample F T K) (hs : Setup F T u) (hc : 1 ≤ c) (a₀ : Wide) (b : Pair F)
    (z : Table.Map Flow.Family) (d : Transfer.Vector F) (A : Transfer.Dual F) (L : Table.Map ℕ) :
    Law F u r a₀ (opposite F T b a₀ c z (Transfer.action F T K a₀ hc z d A L)) := by
  refine ⟨normal F T b a₀ c z (Transfer.action_normal F T K a₀ hc z d A L),?_⟩
  intro w X m hw hm a a' ha ha' f g he
  have hz : Scalar F a₀ z c (evaluate F true a₀ c z) :=
    fun w _ => evaluate_eq F true a₀ hc z w
  have hf : Reads F u r X false a f c (evaluate F false a c f) :=
    fun w _ => evaluate_eq F false a hc f w
  have hg : Reads F u r X false a' g c (evaluate F false a c f) :=
    fun w hw => (he w hw).symm.trans (evaluate_eq F false a hc f w)
  exact (read (p := (a,m,w)) h hs hw hm ha b hc hz hf d A L).trans
    (read (p := (a',m,w)) h hs hw hm ha' b hc hz hg d A L).symm

end Opposite

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
