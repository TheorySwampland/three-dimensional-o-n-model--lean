module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Encoded

/-! Each label pays half the first-round charge. This factor is already present
on the real graph so independent choices multiply in a connected product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical
open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Record (n*b) ha (Common E)) (y : Record n ha (Common E))
    (w : Stage M E U n b ha c D B)
    (a : Bool → Anchor (n*b))

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

namespace Draw

def stage (e : Bool) : Stage M E U n b ha c D B := {w with anchor := a e}

def registration :
    Fusion.Registration (blocks (graph (close n b A ha)))
      (Translation.Vacuum.next (graph (close n b A ha)) x.layer.G x.layer.S)
      y.layer.H y.layer.S (Cluster (n*b)) :=
  (labels a w.positive ha).registration w.width
    ((by decide : 3 ≤ 4).trans w.scale) w.threshold

end Draw

namespace Terms
variable {w}

theorem branch (q : Terms w k p δ R Z H L C) (e : Bool) :
    Terms (Draw.stage w a e) k p δ R Z H L C :=
  ⟨q.radius,q.power,q.grid,q.capacity,q.contact,q.scalar,q.packet,q.slope⟩

def account (q : Terms w k p δ R Z H L C) :
    (Draw.registration x y w a).Sizing (G := x.layer.G) (S := x.layer.S)
      id (rate k) (D*(5*R)) Z :=
  Draw.invoice a w.positive w.width ((by decide : 3 ≤ 4).trans w.scale) w.threshold
    q.grid q.capacity

variable (q : Terms w k p δ R Z H L C)

open Draw

def weighted (q : Terms w k p δ R Z H L C) (j : Cluster (n*b)) :=
  (2:ℝ)⁻¹ • (stage w a (side j)).first q.charge δ (payload j)

theorem weighted_cost (j : Cluster (n*b)) (hj : j ∈ domain n b ha) :
    ‖q.weighted a j‖ ≤ Draw.fee (M.toll A) δ j * multiple c D B p δ b ^ (payload j).card := by
  unfold weighted
  refine (ContinuousMultilinearMap.opNorm_smul_le (2:ℝ)⁻¹ _).trans ?_
  rw [Real.norm_of_nonneg (inv_nonneg.mpr two_pos.le),Draw.fee,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((stage w a (side j)).first_bound
    q.charge δ (member.mp hj)) (inv_nonneg.mpr two_pos.le)

theorem weighted_read (j : Cluster (n*b)) (hj : j ∈ domain n b ha)
    (v : ↥(payload j) → Common E) :
    q.weighted a j (fun i => embed _ (c⁻¹ • v i)) =
      embed _ (extra b p D • ((2:ℝ)⁻¹ • direct (stage w a (side j)) (payload j) v)) := by
  have h := (q.branch a (side j)).first_real (payload j) (member.mp hj) v
  rw [weighted,_root_.smul_apply,h,← map_smul,smul_comm]

def split (q : Terms w k p δ R Z H L C) :
    Cost.Process (g := x.layer) (h := y.layer) (q.account x y a) (Common E) c (extra b p D) where
  op := q.weighted a
  run := fun j v => (2:ℝ)⁻¹ • direct (stage w a (side j)) (payload j) v
  fee j _ := nonnegative _ _ j
  cost := q.weighted_cost a
  real := q.weighted_read a

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
