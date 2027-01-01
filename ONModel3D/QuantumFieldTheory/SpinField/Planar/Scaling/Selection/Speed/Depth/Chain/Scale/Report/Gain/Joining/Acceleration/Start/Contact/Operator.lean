module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Action

/-! Order the length sum before lifting to a continuous linear action. This permits a single Taylor estimate for all lengths and both colors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Contact

open QFTInfra.Foundation (Point radius)
open Network.Flow.Room
open Network.Volume (unitVolume unitVolume_pos)
open Support (Carrier Fiber)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {r u K ε : ℝ} {X Y : Finset Site} {a : Fin w.1} {η : Wide}

variable {d : ℕ}

namespace Setup

variable (p : Setup F T u) (b : End F) (j : Fin d) (η : Wide)
    (z : Table.Map (Index d)) (hz : ‖z‖ ≤ K)

theorem layer_sum (w : Fiber F u r X) :
    Summable (fun n => (p.layer b j η z le_rfl X r n).row.run w) :=
  Local.Row.summable (fun n => (p.layer b j η z le_rfl X r n).row) (sum_fee F T ‖z‖) w

theorem add_layer (y : Table.Map (Index d)) (w : Fiber F u r X) (n : ℕ) :
    (p.layer b j η (z+y) le_rfl X r n).row.run w =
      (p.layer b j η z le_rfl X r n).row.run w +
      (p.layer b j η y le_rfl X r n).row.run w := by
  simp only [PointRow.row,PointRow.all,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PointRow.step,layer,point,factor,scalar]
  split
  · have he (i : Index d) : (z+y).val (Table.Label.of i) = z.val (Table.Label.of i) + y.val (Table.Label.of i) := rfl
    rw [he,mul_add,add_mul,add_div,add_smul]
  rw [add_zero]

theorem smul_layer (a : ℝ) (w : Fiber F u r X) (n : ℕ) :
    (p.layer b j η (a • z) le_rfl X r n).row.run w =
      a • (p.layer b j η z le_rfl X r n).row.run w := by
  simp only [PointRow.row,PointRow.all,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PointRow.step,layer,point,factor,scalar]
  split
  · have he (i : Index d) : (a • z).val (Table.Label.of i) = a * z.val (Table.Label.of i) := rfl
    rw [he,smul_smul]
    congr 1
    ring
  rw [smul_zero]

def linear (p : Setup F T u) (b : End F) (j : Fin d) (η : Wide) (w : Fiber F u r X) :
    Table.Map (Index d) →ₗ[ℝ] N (Site × Fiber F u r X) where
  toFun z := (p.correction b j η z le_rfl X r).run w
  map_add' z y := by
    refine (tsum_congr (p.add_layer b j η z y w)).trans ?_
    exact (p.layer_sum b j η z w).tsum_add (p.layer_sum b j η y w)
  map_smul' a z := by
    refine (tsum_congr (p.smul_layer b j η z a w)).trans ?_
    exact (p.layer_sum b j η z w).tsum_const_smul a

def operator (p : Setup F T u) (b : End F) (j : Fin d) (η : Wide) (w : Fiber F u r X) :
    Table.Map (Index d) →L[ℝ] N (Site × Fiber F u r X) :=
  (p.linear b j η w).mkContinuous (Local.budget F X w.val * fee F T 1) (fun z =>
    ((p.correction b j η z le_rfl X r).bound w).trans_eq (by unfold fee; ring))

theorem operator_apply (w : Fiber F u r X) :
    p.operator b j η w z = (p.correction b j η z hz X r).run w := rfl

end Setup

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
