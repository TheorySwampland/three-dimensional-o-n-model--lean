module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shell.Shift
import Mathlib.Tactic.Positivity

/-! Form one operator for all delayed rows of a symbol at a fixed width. The observable at the new point still acts on the rightmost argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Network
open Network.Flow (Wide Frame Tuning Weight Symbol)
open scoped Topology _root_.Ring

variable {P G W : Type} [MeasurableSpace P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {κ : Type} {F : Frame κ} {o : F.Tables} {δ τ : ℝ}
    {M : F.Tables → G →L[ℝ] G}

local notation "Col" => G →L[ℝ] W
local notation "Mtx" => W →L[ℝ] W
local notation "Op" => G →L[ℝ] G
local notation "Act" => (G →L[ℝ] W) →L[ℝ] G →L[ℝ] W

def level (P : Type) [MeasurableSpace P] (n : ℕ) :
    Table.Map (P × ℕ) →L[ℝ] Table.Map P :=
  Flow.pullback (fun p => (p,n)) (measurable_id.prodMk measurable_const)
    (fun _ => 1) measurable_const zero_le_one fun _ => (abs_one (α := ℝ)).le

theorem level_apply (n : ℕ) (Y : Table.Map (P × ℕ)) (p : P) : level P n Y p = Y (p,n) :=
  one_mul _

theorem level_bound (P : Type) [MeasurableSpace P] (n : ℕ) : ‖level P n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  refine (Table.norm_le (norm_nonneg _)).mpr fun p => ?_
  rw [level_apply]
  exact Table.norm_eval_le _ _

def fee (L : Table.Map P →L[ℝ] W →L[ℝ] W) (c : ℕ → ℝ) (n : ℕ) :
    Table.Map (P × ℕ) →L[ℝ] W →L[ℝ] W := c n • L.comp (level P n)

private theorem scaled_comp {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L : B →L[ℝ] C) (a : A →L[ℝ] B) (ha : ‖a‖ ≤ 1) (c : ℝ) :
    ‖c • L.comp a‖ ≤ |c| * ‖L‖ := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((L.opNorm_comp_le a).trans
    (mul_le_of_le_one_right (norm_nonneg _) ha)) (abs_nonneg _)

theorem fee_bound (L : Table.Map P →L[ℝ] W →L[ℝ] W) (c : ℕ → ℝ) (n : ℕ) :
    ‖fee L c n‖ ≤ |c n| * ‖L‖ :=
  scaled_comp (A := Table.Map (P × ℕ)) (B := Table.Map P) (C := W →L[ℝ] W)
    L (level P n) (level_bound P n) (c n)

def lifted (S : F.Quantity o (P × ℕ)) (α : Wide)
    (L : Table.Map P →L[ℝ] W →L[ℝ] W) (c : ℕ → ℝ)
    (k : ℕ) (out : Bool) (d : ℕ) (τ : ℝ) (T : F.Tables) (M : Op) : Act :=
  delayed τ (Shell.jump k out d) (fee L c) (slice _ α (S.map T)) (charges τ (1+M))

theorem lifted_analytic [CompleteSpace G] (S : F.Quantity o (P × ℕ)) (α : Wide)
    (L : Table.Map P →L[ℝ] W →L[ℝ] W) (c : ℕ → ℝ)
    (k : ℕ) (out : Bool) (d : ℕ) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hm : AnalyticAt ℝ M o) (h₀ : M o = 0) :
    AnalyticAt ℝ (fun T => lifted S α L c k out d τ T (M T)) o :=
  analytic_delayed hτ _ _ (((slice _ α).analyticAt _).comp S.analytic) hm h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary
end
