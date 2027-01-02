module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Integral.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Layer
import Mathlib.Tactic.Positivity

/-! Assemble all relative periods before selecting an exterior branch. The two copies of time zero in the output array agree by construction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide Tuning Hulled)
open Resolve (Both branch)
open Real (exp log)
open Time (Margin)
open Term (Address budget)
open scoped Topology Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1536
set_option maxRecDepth 5100
variable {κ : Type} {F : Frame κ} {δ γ : ℝ}

variable {ι X : Type} [Fintype ι] [MeasurableSpace ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : Rate F δ γ)

local notation "Inputs" => Both (X →L[ℝ] (ι → ℝ))
local notation "Outputs" => Both (X →L[ℝ] Table.Map Hulled)
local notation "W" => Table.Map (Address ι)

def bill (ι : Type) [Fintype ι] (j : ℤ) :=
  amount F δ ι * (Time.discount F (δ/2)/c.ρ)^j.natAbs

theorem bill_pos (ι : Type) [Fintype ι] (j : ℤ) : 0 ≤ bill c ι j :=
  mul_nonneg (amount_nonneg _ _ _) (pow_pos c.decay.1 _).le

theorem bill_summable (ι : Type) [Fintype ι] : Summable (bill c ι) := by
  have hs := (summable_geometric_of_lt_one c.decay.1.le c.decay.2).mul_left (amount F δ ι)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [bill] using hs

def wave (X ι : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι] [MeasurableSpace ι]
    (j : ℤ) : Table.Map (Address ι) →L[ℝ] Both (X →L[ℝ] (ι → ℝ)) →L[ℝ]
      Both (X →L[ℝ] Table.Map Hulled) :=
  Exterior.array₂ (pulse c X ι j) (bill_pos c ι j) (pulse_bound c j)

theorem wave_read (j a : ℤ) (x : W) (z : Inputs) :
    branch a (wave c X ι j x z) = pulse c X ι j a x z :=
  Exterior.array₂_read ..

theorem wave_price (j : ℤ) (x : W) (z : Inputs) :
    ‖wave c X ι j x z‖ ≤ bill c ι j * ‖x‖ * ‖z‖ :=
  ((wave c X ι j).le_opNorm₂ x z).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Exterior.array₂_bound (pulse c X ι j) (bill_pos c ι j) (pulse_bound c j))
      (norm_nonneg x)) (norm_nonneg z))

def kernel (X ι : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι] [MeasurableSpace ι] :
    Table.Map (Address ι) →L[ℝ] Both (X →L[ℝ] (ι → ℝ)) →L[ℝ]
      Both (X →L[ℝ] Table.Map Hulled) :=
  Fold.assemble_layers (H := Table.Map (Address ι)) (Q := Both (X →L[ℝ] (ι → ℝ)))
    (U' := Both (X →L[ℝ] Table.Map Hulled)) (wave c X ι)

theorem kernel_sum (x : W) (z : Inputs) :
    HasSum (fun j : ℤ => wave c X ι j x z) (kernel c X ι x z) :=
  Fold.assemble_apply (wave c X ι) (bill_summable c ι) (bill_pos c ι) (wave_price c) x z

theorem matched (x : W) (z : Inputs) : Exterior.matched (kernel c X ι x z) := by
  have hs := kernel_sum c x z
  have he : Exterior.sync (kernel c X ι x z) = kernel c X ι x z :=
    ((Exterior.sync.hasSum hs).congr_fun
      (g := fun j => wave c X ι j x z) fun j =>
      (Exterior.sync_fixed (Exterior.array₂_matched ..)).symm).unique hs
  have hm := Exterior.sync_matched (kernel c X ι x z)
  rwa [he] at hm

theorem kernel_entry (x : W) (z : Inputs) (y : X) (a : ℤ) (p : Hulled) :
    HasSum (fun j => pulse c X ι j a x z y p) (branch a (kernel c X ι x z) y p) := by
  have h := (branch a).hasSum (kernel_sum c x z)
  have he := ((Table.eval p).comp (ContinuousLinearMap.apply ℝ (Table.Map Hulled) y)).hasSum h
  exact he.congr_fun fun j => congrArg (fun L : X →L[ℝ] Table.Map Hulled => L y p)
    (wave_read c j a x z).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral
end
