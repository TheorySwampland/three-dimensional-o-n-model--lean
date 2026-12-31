module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Result
import Mathlib.Tactic.NormNum

/-! Change the energy coordinates by viewing the local column
through the second calibration. At the center both descriptions
use the same orthonormal basis, so the change is the identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Critical
open Eliminate (low Label realize)
open Equator.Rigid (normalizedKernel)
open Letter.Packet.Field.Annulus.Symmetry (sector fixed fixedEigen mem_eigen)
open Mobius.Table (Outside)
open Slot (Room Placement table)
open ContinuousLinearMap (adjoint)
open Chart (analytic_comp)

variable {Q : FieldLaw 2} {Δ a b q : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {r : ℕ}
    {s : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {y : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {z : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c : κ → Label a b →₀ ℝ} {d d' : κ → Outside →₀ ℝ}
    {F H : Frame κ} {N M : Tuning κ} {u : Wide}
    (A : Result s e y z c d F N) (B : Result s e y z c d' H M)
    (h : Room F q u (F.ratio.val^3)) (p : Placement F q)

local notation "E" => (Fin r → ℝ)
local notation "S" => (Invariant.spread s e y)
local notation "P" => (Invariant.fold s e y)

def transition (x : Space F H) : E →L[ℝ] E :=
  B.data.project.comp ((P).comp ((exterior H h (table A) (left x)).comp
    (localColumn A.solution h p S (left x))))

set_option maxHeartbeats 800000 in
theorem transition_analytic :
    AnalyticAt ℝ (transition A B h p) (base F H (table A) (table B) u.val) := by
  have he := analytic_comp (exterior_analytic H h (table A) _)
    (localColumn_analytic h p S A.data)
  have hf := analytic_comp (analyticAt_const (v := B.data.project))
    (analytic_comp (analyticAt_const (v := P)) he)
  exact hf.comp_of_eq (left.analyticAt _) (left_pair _)

set_option maxHeartbeats 800000 in
theorem transition_base (hA : F.protect = H.protect)
    (hd : Invariant.Intertwines s (realize e d Q Δ)) :
    transition A B h p (base F H (table A) (table B) u.val) = 1 := by
  let I := (fixed s.system s.orthogonal).subtypeL.comp (Invariant.energy s z)
  have hB : 1 < F.ratio.val := one_lt_pow₀ F.period_gt F.long_pos
  have he (w : E) :
      F.ratio.val^3 • radial (normalizedKernel Q) Δ F.ratio.val ((I) w) = (I) w := by
    have hh := radial_fixed_iff (x := (I) w) s.system hB (show (3:ℝ) < 44 by norm_num)
    rw [Real.rpow_ofNat] at hh
    exact hh.mpr (mem_eigen.mp ((Coordinate.chart z).symm w).property.1)
  have hl : (S).comp A.data.column = (Coordinate.read e (adjoint (realize e d Q Δ))).comp (I) := by
    rw [A.column]
    exact ContinuousLinearMap.ext fun w =>
      Invariant.expand s e y (Invariant.reads s hd (Invariant.energy s z w))
  have hm := read_base A.valid B.valid hA A.control A.data h p S (I) he hl
  have h₀ : left (base F H (table A) (table B) u.val) = F.slice (table A) u.width :=
    left_pair _
  rw [transition,h₀,hm,← B.column,B.data.normalized]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
end
