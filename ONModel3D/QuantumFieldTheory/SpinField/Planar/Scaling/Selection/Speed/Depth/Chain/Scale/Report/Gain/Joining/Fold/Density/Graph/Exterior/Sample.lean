module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Roll
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shell.Shift
import Mathlib.Tactic.Positivity

/-! Apply the measured matrix at the observation time and read the column at the shifted time. The time variation is already paid for in the measured table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Network Resolve
open Shell (jump)
open scoped Classical Topology

variable {X D E P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace P] {γ η ρ σ : ℝ} {k d : ℕ} {c : ℕ → ℝ}

local notation "Col" => D →L[ℝ] E
local notation "Hist" => Both (D →L[ℝ] E)
local notation "Info" => Table.Map (Line.Index P)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 8192

def sample (P : Type) [MeasurableSpace P] (t : ℤ) (j : ℕ) :
    Table.Map (Line.Index P) →L[ℝ] Table.Map P :=
  Flow.pullback (fun p => (t,p,j))
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    (fun _ => 1) measurable_const zero_le_one fun _ => (abs_one (α := ℝ)).le

theorem sample_apply (a : Info) (t : ℤ) (j : ℕ) (p : P) :
    sample P t j a p = a (t,p,j) := one_mul _

theorem sample_le (a : Info) (t : ℤ) (j : ℕ) : ‖sample P t j a‖ ≤ ‖a‖ := by
  refine (Table.norm_le (norm_nonneg _)).mpr fun p => ?_
  rw [sample_apply]
  exact Table.norm_eval_le _ _

def fiber (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] (η : ℝ) (m : ℤ)
    (L : Table.Map P →L[ℝ] E →L[ℝ] E) (j : ℕ) (t : ℤ) :
    Table.Map (Line.Index P) →L[ℝ] Both (D →L[ℝ] E) →L[ℝ] D →L[ℝ] E :=
  (slot D η m t).comp (L.comp (sample P t j))

theorem fiber_bound (hη : η ∈ Set.Ioc (0:ℝ) 1) (m : ℤ)
    (L : Table.Map P →L[ℝ] E →L[ℝ] E) (j : ℕ) (t : ℤ) (a : Info) (u : Hist) :
    ‖fiber D η m L j t a u‖ ≤ (weight η m)⁻¹ * ‖L‖ * ‖a‖ * ‖u‖ := by
  have hs := (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (sample_le a t j) (norm_nonneg _))
  rw [mul_assoc (weight η m)⁻¹ ‖L‖]
  exact (slot_bound hη m t _ u).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (weight_pos hη.1 _).le)) (norm_nonneg _))

def localRow (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] (η : ℝ) (m : ℤ)
    (L : Table.Map P →L[ℝ] E →L[ℝ] E) (j : ℕ) :
    Table.Map (Line.Index P) →L[ℝ] Both (D →L[ℝ] E) →L[ℝ] Both (D →L[ℝ] E) :=
  if h : η ∈ Set.Ioc (0:ℝ) 1 then
    array₂ (fiber D η m L j) (mul_nonneg (inv_nonneg.mpr (weight_pos h.1 m).le)
      (norm_nonneg L)) (fiber_bound h m L j)
  else 0

theorem localRow_bound (hη : η ∈ Set.Ioc (0:ℝ) 1) (m : ℤ)
    (L : Table.Map P →L[ℝ] E →L[ℝ] E) (j : ℕ) (a : Info) (u : Hist) :
    ‖localRow D η m L j a u‖ ≤ (weight η m)⁻¹ * ‖L‖ * ‖a‖ * ‖u‖ := by
  rw [localRow,dite_eq_left hη,Prod.norm_def]
  have h := weight_pos hη.1 m
  exact max_le (Flow.Seq.norm_of (by positivity) fun i : ℕ => fiber_bound hη m L j i a u)
    (Flow.Seq.norm_of (by positivity) fun i : ℕ => fiber_bound hη m L j (-(i:ℤ)) a u)

theorem localRow_at (hη : η ∈ Set.Ioc (0:ℝ) 1) (m : ℤ)
    (L : Table.Map P →L[ℝ] E →L[ℝ] E) (j : ℕ) (a : Info) (u : Hist) (t : ℤ) :
    branch t (localRow D η m L j a u) =
      (weight η t * (weight η (t+m))⁻¹) • (L (sample P t j a)).comp (branch (t+m) u) := by
  rw [localRow,dite_eq_left hη,array₂_read]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
