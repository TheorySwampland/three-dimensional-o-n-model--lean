module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Prefix
import Mathlib.Tactic.Positivity

/-! Turn a uniform bound for the multilinear coefficients into one table-valued multilinear map on the clock and length indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Line (fee)
open scoped Topology Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {r ρ σ : ℝ}

abbrev Axis := Line.Index Unit
abbrev Grid := Table.Map Axis

variable {n : ℕ} {C : ℝ} {f : Axis → X [×n]→L[ℝ] ℝ}

theorem grid_bound (h : ∀ b, ‖f b‖ ≤ C) (x : Fin n → X) (b : Axis) :
    ‖f b x‖ ≤ C * ∏ i, ‖x i‖ :=
  ((f b).le_opNorm x).trans (mul_le_mul_of_nonneg_right (h b) (by positivity))

def grid (hC : 0 ≤ C) (h : ∀ b, ‖f b‖ ≤ C) : X [×n]→L[ℝ] Grid :=
  MultilinearMap.mkContinuous
    { toFun := fun x => Table.ofBound (fun b => f b x) .of_discrete _ (grid_bound h x)
      map_update_add' := fun x i u z => Table.ext fun b => (f b).map_update_add x i u z
      map_update_smul' := fun x i a z => Table.ext fun b => (f b).map_update_smul x i a z }
    C fun x => (Table.norm_le (mul_nonneg hC (by positivity))).mpr (grid_bound h x)

theorem grid_entry (hC : 0 ≤ C) (h : ∀ b, ‖f b‖ ≤ C) (x : Fin n → X) (b : Axis) :
    grid hC h x b = f b x := rfl

theorem grid_norm (hC : 0 ≤ C) (h : ∀ b, ‖f b‖ ≤ C) :
    ‖grid hC h‖ ≤ C :=
  MultilinearMap.mkContinuous_norm_le _ hC _

def Scaled (good : ℕ → Prop) (ρ σ : ℝ) (J : Steps X) (U : Family ℕ X Grid) : Prop :=
  ∀ s, good s → ∀ n x a j, U s n x (a,(),j) = fee ρ σ a j * J a j s n x

theorem Scaled.bound {good : ℕ → Prop} {J : Steps X} {U : Family ℕ X Grid}
    (h : Scaled good ρ σ J U) (s : ℕ) (hs : good s)
    (n : ℕ) (a : ℤ) (j : ℕ) : ‖fee ρ σ a j • J a j s n‖ ≤ ‖U s n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun x => ?_
  change ‖fee ρ σ a j * J a j s n x‖ ≤ _
  erw [← h s hs n x a j]
  exact (Table.norm_eval_le _ _).trans ((U s n).le_opNorm x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end
