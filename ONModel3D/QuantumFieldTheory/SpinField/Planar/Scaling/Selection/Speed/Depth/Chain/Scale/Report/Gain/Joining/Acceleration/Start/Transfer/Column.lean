module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.System

/-! Transport the solved column and dual matrix to the frame with stronger mark prices, using the exact equality of the endpoint lists. -/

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

namespace RealArc

variable {G : Frame κ} {o : F.Tables} {g : G.Tables} {a₀ : Wide}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Local.Repricing F G c a₀ o g x y)

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} (s : F.Solvable ι T d o W)

def lift (he : G.ends = F.ends) (i : Fin G.ends.count) : Fin F.ends.count :=
  Fin.cast (congrArg Ends.count he) i

def column (v : ℝ → Fin d → ℝ) (t : ℝ) : Vector G :=
  fun i => ∑ j, v t j * sampled (atoms s) a₀ x t (lift e.ends i,j)

def matrix (t : ℝ) : Dual G :=
  fun i => sampled (dual s) a₀ x t (lift e.ends i.1,lift e.ends i.2)

theorem column_analytic {v : ℝ → Fin d → ℝ} (hv : AnalyticAt ℝ v 0) :
    AnalyticAt ℝ (column e s v) 0 := by
  unfold column
  refine analyticAt_pi_iff.mpr fun i => Finset.analyticAt_fun_sum _ fun j _ => ?_
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).analyticAt _).comp hv).mul
    (((Table.eval (lift e.ends i,j)).analyticAt _).comp (sampled_analytic e (atoms s)))

theorem matrix_analytic : AnalyticAt ℝ (matrix e s) 0 := by
  unfold matrix
  refine analyticAt_pi_iff.mpr fun i => ?_
  exact ((Table.eval (lift e.ends i.1,lift e.ends i.2)).analyticAt _).comp
    (sampled_analytic e (dual s))

theorem column_form (v : ℝ → Fin d → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, column e s v t i =
      ∑ j, v t j * (atoms s).form (Start.Contact.raw F o a₀ x t) (lift e.ends i,j) := by
  filter_upwards [sampled_form e (atoms s) rfl] with t he i
  exact Finset.sum_congr rfl fun j _ => congrArg (v t j * ·) (he _)

theorem matrix_form :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, matrix e s t i =
      (dual s).form (Start.Contact.raw F o a₀ x t) (lift e.ends i.1,lift e.ends i.2) := by
  filter_upwards [sampled_form e (dual s) rfl] with t he i
  exact he _

end RealArc

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
