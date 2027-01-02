module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Adjust.Flat
import Mathlib.Tactic.Positivity

/-! Unpack the signed slots of a finite boundary response at one physical width. All slots use the same column basis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Network
open Fold.Time
open Network.Flow (Wide Frame)
open Chart.Phase (along geometric folded)
open scoped Topology _root_.Ring Classical

variable {P : Type} [Fintype P] [MeasurableSpace P]
    {r : ℕ} {τ θ : ℝ} {κ : Type} {F : Frame κ} {o : F.Tables}
    {S : F.Quantity o (P × Fin r)}

local notation "G₀" => Fin r → ℝ
local notation "W₀" => P → ℝ
local notation "M₀" => (Fin r → ℝ) →L[ℝ] Fin r → ℝ
local notation "A₀" => (Fin r → ℝ) →L[ℝ] P → ℝ

def slice (P : Type) [MeasurableSpace P] (u : Wide) :
    Table.Map (Wide × P) →L[ℝ] Table.Map P :=
  Flow.pullback (fun p => (u,p)) (measurable_const.prodMk measurable_id)
    (fun _ => 1) measurable_const zero_le_one fun _ => (abs_one (α := ℝ)).le

theorem slice_apply {P : Type} [MeasurableSpace P] (u : Wide) (T : Table.Map (Wide × P))
    (p : P) : slice P u T p = T (u,p) := one_mul _

def piece (τ : ℝ) (u : Wide) (n : ℤ) :
    Slots (P × Fin r) →L[ℝ] (Fin r → ℝ) →L[ℝ] P → ℝ :=
  τ^n.natAbs • Flow.matrix.comp (Time.pick _ u n)

theorem entry_piece (τ : ℝ) (u : Wide) (n : ℤ) (Y : Slots (P × Fin r)) (p : P) (j : Fin r) :
    Flow.entry p j (piece τ u n Y) = τ^n.natAbs * Y (u,n,p,j) := by
  rw [piece,_root_.smul_apply,map_smul,ContinuousLinearMap.comp_apply,
    Flow.entry_matrix,Time.pick_apply,smul_eq_mul]

theorem piece_bound (u : Wide) (ht : 0 ≤ τ) (n : ℤ) :
    ‖piece (P := P) (r := r) τ u n‖ ≤
      ‖(Flow.matrix : Table.Map (P × Fin r) →L[ℝ] (A₀))‖ * τ^n.natAbs := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [piece,_root_.smul_apply,norm_smul_of_nonneg (pow_nonneg ht _),
    ContinuousLinearMap.comp_apply,mul_comm ‖(Flow.matrix : Table.Map (P × Fin r) →L[ℝ] (A₀))‖,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (((Flow.matrix : Table.Map (P × Fin r) →L[ℝ] (A₀)).le_opNorm (Time.pick _ u n x)).trans
    (mul_le_mul_of_nonneg_left (Time.pick_norm _ _ _) (norm_nonneg _))) (pow_nonneg ht _)

theorem piece_paid (u : Wide) (ht : 0 ≤ τ) (h : τ < θ) :
    PaidLayers θ (piece (P := P) (r := r) τ u) :=
  layers_of_decay ht h (piece_bound u ht)

def base (S : F.Quantity o (P × Fin r)) (u : Wide) (T : F.Tables) : A₀ :=
  Flow.matrix (slice _ u (S.map T))

def test (p : P) : (P → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : P => ℝ) p

theorem piece_sum (h : Flat τ S) (u : Wide) (T : F.Tables) (p : P) :
    HasSum (fun n => (test p).comp (piece τ u n (h.map T))) ((test p).comp (base S u T)) := by
  refine single_row fun j => ?_
  have he := h.sum T u (p,j)
  have hdec : (instDecidableEqFin r : DecidableEq (Fin r)) =
      fun i j => Classical.propDecidable (i = j) := Subsingleton.elim _ _
  rw [hdec]
  change HasSum (fun n => Flow.entry p j (piece τ u n (h.map T)))
    (Flow.entry p j (base S u T))
  simp only [base,entry_piece,Flow.entry_matrix,slice_apply]
  simpa only [mul_one] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary
end
