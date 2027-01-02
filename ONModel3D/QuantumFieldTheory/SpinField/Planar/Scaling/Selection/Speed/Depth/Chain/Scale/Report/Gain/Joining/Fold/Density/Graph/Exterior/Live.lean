module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Sample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing time-dependent shells as an operator. The extra shell discount is removed before the geometric payment is applied. -/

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

def rate (η σ : ℝ) (k : ℕ) := (1/2:ℝ)/(σ*η^k)

def costRow (η : ℝ) (k d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E) :=
  ((η^k)^d)⁻¹ * ‖L‖

def row (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] (η σ : ℝ)
    (out : Bool) (k d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E) (c : ℕ → ℝ) (j : ℕ) :
    Table.Map (Line.Index P) →L[ℝ] Both (D →L[ℝ] E) →L[ℝ] Both (D →L[ℝ] E) :=
  (c j * (σ^j)⁻¹) • localRow D η (jump k out d j) L j

theorem rate_lt (hk : 1/2 < σ*η^k) : rate η σ k ∈ Set.Ioo (0:ℝ) 1 := by
  have h : 0 < σ*η^k := (by norm_num : (0:ℝ) < 1/2).trans hk
  exact ⟨div_pos (by norm_num) h,(div_lt_one h).mpr hk⟩

theorem row_bound
    (hη : η ∈ Set.Ioc (0:ℝ) 1) (hσ : 0 < σ) (out : Bool) (k d : ℕ)
    (L : Table.Map P →L[ℝ] E →L[ℝ] E) (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) (j : ℕ)
    (a : Info) (u : Hist) :
    ‖row D η σ out k d L c j a u‖ ≤ costRow η k d L * rate η σ k ^ j * ‖a‖ * ‖u‖ := by
  have hp := hη.1
  rw [row,_root_.smul_apply,_root_.smul_apply,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < (σ^j)⁻¹)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (hc j) (by positivity))
    (localRow_bound hη _ L j a u) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [weight,Shell.jump_size,pow_mul,pow_add,mul_inv,costRow,rate,
    div_eq_mul_inv (1/2:ℝ) (σ*η^k),mul_inv,mul_pow,mul_pow,inv_pow,inv_pow]
  ring

def live (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] (η σ : ℝ)
    (out : Bool) (k d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E) (c : ℕ → ℝ) :
    Table.Map (Line.Index P) →L[ℝ] Both (D →L[ℝ] E) →L[ℝ] Both (D →L[ℝ] E) :=
  ∑' j, row D η σ out k d L c j

theorem live_sum [CompleteSpace E]
    (hη : η ∈ Set.Ioc (0:ℝ) 1) (hσ : 0 < σ) (hk : 1/2 < σ*η^k)
    (out : Bool) (d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E)
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) (a : Info) (u : Hist) :
    HasSum (fun j => row D η σ out k d L c j a u) (live D η σ out k d L c a u) := by
  have hr := rate_lt hk
  have h := hη.1
  have hb := hr.1
  exact Boundary.gather_sum (row D η σ out k d L c)
    ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left (costRow η k d L))
    (fun _ => by unfold costRow; positivity) (row_bound hη hσ out k d L hc) a u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
