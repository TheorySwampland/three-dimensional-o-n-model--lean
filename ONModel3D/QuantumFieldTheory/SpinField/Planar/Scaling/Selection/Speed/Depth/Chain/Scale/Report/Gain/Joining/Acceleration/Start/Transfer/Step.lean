module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Read

/-! Opening one obstructing sphere deletes one mark. The multiplier restores precisely that mark in both the plain and split terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

abbrev Dual (F : Frame κ) := Pair F → ℝ

def split (F : Frame κ) (j : Bool) (K : ℝ) (a₀ : Wide) (k : Bool)
    (D : Bool → Kernel) (z : Table.Map Flow.Family) (A : Dual F) : Kernel :=
  (bypass F j K).comp (D j) - ∑ b, A b • branch F j K a₀ b D z k

def opened (F : Frame κ) (T : Tuning κ) (K : ℝ) (a₀ : Wide) (hc : 1 ≤ c)
    (z : Table.Map Flow.Family) (d : Vector F) (A : Dual F) : ℕ → Bool → Kernel
  | 0, j => terminal F T K j hc (extend F a₀ z) d
  | n+1, j =>
    let D := opened F T K a₀ hc z d A n
    select (blocked F) (blocked_meas F)
      (c • select (inside F) (inside_meas F)
        (split F j K a₀ true D z A) (split F j K a₀ false D z A))
      (terminal F T K j hc (extend F a₀ z) d)

variable (F : Frame κ) (T : Tuning κ) (K : ℝ) (a₀ : Wide) (hc : 1 ≤ c)
  (z : Table.Map Flow.Family) (d : Vector F) (A : Dual F)

theorem split_normal (j k : Bool) {D : Bool → Kernel} (h : ∀ j, Normal (D j)) :
    Normal (split F j K a₀ k D z A) :=
  ((normal_control (dropLimit_pos F K).le (dropRatio_meas F j)
    (measurable_dropped F)).comp (h j)).sub
      (Normal.sum _ fun b _ => smul_normal (branch_normal F j K a₀ b h z k))

theorem opened_normal (n : ℕ) (j : Bool) :
    Normal (opened F T K a₀ hc z d A n j) := by
  induction n generalizing j with
  | zero => exact terminal_normal F T K j hc _ _
  | succ n ih =>
    rw [opened]
    exact select_normal (blocked_meas _) (smul_normal
      (select_normal (inside_meas _) (split_normal _ _ _ _ _ _ _ ih)
        (split_normal _ _ _ _ _ _ _ ih))) (terminal_normal F T K j hc _ _)

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
