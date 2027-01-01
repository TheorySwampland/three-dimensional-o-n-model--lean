module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Step

/-! The finite opening recursion is analytic in the word table, the column, and the dual matrix. The clipping constants never depend on these inputs. -/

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

variable (F : Frame κ) (T : Tuning κ) (K : ℝ) (a₀ : Wide) (hc : 1 ≤ c)
    {z : ℝ → Table.Map Flow.Family} {d : ℝ → Vector F} {A : ℝ → Dual F}

theorem split_analytic (hz : AnalyticAt ℝ z 0) (hA : AnalyticAt ℝ A 0) (j k : Bool)
    {D : ℝ → Bool → Kernel} (hD : ∀ i, AnalyticAt ℝ (fun t => D t i) 0) :
    AnalyticAt ℝ (fun t => split F j K a₀ k (D t) (z t) (A t)) 0 := by
  unfold split
  refine (analytic_comp analyticAt_const (hD j)).sub (Finset.analyticAt_fun_sum _ fun b _ => ?_)
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Pair F => ℝ) b).analyticAt _).comp
    hA).smul (branch_analytic F j K a₀ b hD hz k)

theorem opened_analytic (hz : AnalyticAt ℝ z 0) (hd : AnalyticAt ℝ d 0)
    (hA : AnalyticAt ℝ A 0) (n : ℕ) (j : Bool) :
    AnalyticAt ℝ (fun t => opened F T K a₀ hc (z t) (d t) (A t) n j) 0 := by
  have ht (j : Bool) := terminal_analytic F T K j hc (((extend F a₀).analyticAt _).comp hz) hd
  induction n generalizing j with
  | zero => exact ht j
  | succ n ih =>
    simp only [opened]
    exact select_analytic (blocked_meas F)
      ((analyticAt_const (v := c)).smul (select_analytic (inside_meas F)
        (split_analytic F K a₀ hz hA j true ih)
        (split_analytic F K a₀ hz hA j false ih))) (ht j)

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
