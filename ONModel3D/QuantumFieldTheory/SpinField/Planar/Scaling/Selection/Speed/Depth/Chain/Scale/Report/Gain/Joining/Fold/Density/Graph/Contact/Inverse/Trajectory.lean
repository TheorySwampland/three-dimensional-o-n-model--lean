module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Orbit

/-! The two histories of a right-acting period are evaluated on a common input map. The signed powers are read only after applying the inverse weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Network Resolve
open Chart.Phase (along geometric)
open scoped Topology _root_.Ring

variable {D E G X : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "Op" => G →L[ℝ] G
local notation "Col" => G →L[ℝ] E
local notation "Act" => E →L[ℝ] E
local notation "View" => D →L[ℝ] G
local notation "History" => Both (D →L[ℝ] E)
variable {M : G →L[ℝ] G} {γ : ℝ}

open Exterior (roll unweight weight)
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1536

abbrev trajectory (γ : ℝ) (M : Op) (Y : Col) (R : View) : History :=
  Exterior.orbit D γ M Y R

theorem trajectory_at (hγ : γ ∈ Set.Ioc (0:ℝ) 1)
    (hM : IsUnit M) (hf : IsUnit (Resolve.upper D γ M)) (hb : IsUnit (Resolve.lower D γ M))
    (Y : Col) (R : View) (n : ℤ) (x : D) :
    unweight γ n (trajectory γ M Y R) x = Y (along M n (R x)) := by
  rw [trajectory,Exterior.orbit,ContinuousLinearMap.comp_apply,Exterior.roll_at hγ,add_zero,unweight,branch_analytic hM hf hb,
    _root_.smul_apply,ContinuousLinearMap.comp_apply,← Exterior.weight,
    inv_smul_smul₀ (Exterior.weight_pos hγ.1 _).ne']

theorem trajectory_matched (hγ : γ ∈ Set.Ioc (0:ℝ) 1)
    (M : Op) (Y : Col) (R : View) : Exterior.matched (trajectory γ M Y R) :=
  Exterior.roll_matched hγ ..

variable [CompleteSpace G] {o : X} {m : X → G →L[ℝ] G} {y : X → G →L[ℝ] E} {r : X → D →L[ℝ] G}

theorem trajectory_analytic (hγ : γ ∈ Set.Ioo (0:ℝ) 1)
    (hm : AnalyticAt ℝ m o) (h₀ : m o = 1)
    (hy : AnalyticAt ℝ y o) (hr : AnalyticAt ℝ r o) :
    AnalyticAt ℝ (fun z => trajectory γ (m z) (y z) (r z)) o := by
  exact Flow.analytic_apply (Exterior.orbit_analytic D hγ hm h₀ hy) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
