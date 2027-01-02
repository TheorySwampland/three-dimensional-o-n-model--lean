module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Restrict.Pass

/-! A new arm consists of the first inner template and a linear
combination of further inner templates. Testing it against an
old word requires only one additional template at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match

open Network Network.Flow Finset
open Flow.Mark (Space Book)
open Reconcile
open Reconcile.Dynamic (dual packet)
open Exterior.Measured.Restrict
open WordJet (Direction)
open Graph.Measure (Agrees Supported)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {b : Book κ} {F : Frame κ}
    {O : Multiset Flow.Mark.Leg → Prop} {X Y : Space Direction}
    {L L' : Space Direction →ₗ[Direction] Direction}
    (he : F.ends = b.ends) (h : Agrees L L' O (2*Endpoint.length F))

include he

theorem tested (hx : Same (Endpoint.length F) L L' X) (g : Sphere) (n : ℕ)
    (hy : L' (Y * X) = L (Y * X)) :
    L' (packet b L (dual b L) F.ratio g Y n * X) =
      L (packet b L (dual b L) F.ratio g Y n * X) := by
  induction n with
  | zero => exact hy
  | succ n ih =>
    rw [packet,Dynamic.erase,sub_mul,map_sub,map_sub,ih,sum_mul,map_sum,map_sum]
    refine congrArg (_ - ·) (sum_congr rfl fun i _ => ?_)
    rw [smul_mul_assoc,map_smul,map_smul]
    refine congrArg (_ • ·) ?_
    rw [Flow.Joint.Density.Wall.front he,sum_mul,map_sum,map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc,map_smul,map_smul,hx.tested ((F.ends.inner k).at F.ends.unit (Book.sphere F.ratio g n))
      (Endpoint.inner_length F k)]

include h

theorem pieces (g : Sphere) (l : ℕ) (w : Fin F.ends.count) :
    piece b F L' g l w = piece b F L g l w ∧
      L' (piece b F L g l w) = L (piece b F L g l w) := by
  have hx := short h (w := (F.ends.inner w).at F.ends.unit (F.sink (l+1) g))
    (Endpoint.inner_length F w)
  obtain ⟨ht,hr⟩ := pass he h hx (F.sink l g) l
  simp only [Touch.through_apply] at ht hr
  exact ⟨ht,hr.read⟩

theorem pair (hx : Supported O X) (g : Sphere) (l : ℕ) (w : Fin F.ends.count) :
    L' (X * piece b F L' g l w) = L (X * piece b F L g l w) := by
  rw [(pieces he h g l w).1,mul_comm X]
  have ht := previous h hx
  exact tested he ht _ _ (ht.tested ((F.ends.inner w).at F.ends.unit (F.sink (l+1) g))
    (Endpoint.inner_length F w))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match
end
