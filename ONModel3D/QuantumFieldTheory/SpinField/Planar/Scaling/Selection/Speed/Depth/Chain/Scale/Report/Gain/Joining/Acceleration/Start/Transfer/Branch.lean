module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Terminal

/-! At a split, the update either continues on the exterior or finishes on the scalar interior. In both cases the operator returns the exterior word for the next derivative. -/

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

def branch (F : Frame κ) (j : Bool) (K : ℝ) (a₀ : Wide) (b : Pair F)
    (D : Bool → Kernel) (z : Table.Map Flow.Family) : Bool → Kernel
  | true => (times (N.pre (nextIn F a₀ b) (measurable_nextIn ..) (D true z))).comp
      (skip F j K a₀ b)
  | false => (times (N.pre (inner F b) (measurable_inner ..) z)).comp
      ((descend F j K a₀ b).comp (D j))

variable (F : Frame κ) (j : Bool) (K : ℝ) (a₀ : Wide) (b : Pair F)

theorem branch_normal {D : Bool → Kernel} (h : ∀ j, Normal (D j))
    (z : Table.Map Flow.Family) (k : Bool) : Normal (branch F j K a₀ b D z k) := by
  cases k
  · exact (normal_times _).comp ((normal_control _ (splitRatio_meas ..)
      (measurable_nextOut ..)).comp (h j))
  exact (normal_times _).comp (normal_control _ (splitRatio_meas ..) (measurable_outer ..))

theorem branch_analytic {D : ℝ → Bool → Kernel} {z : ℝ → Table.Map Flow.Family}
    (hd : ∀ j, AnalyticAt ℝ (fun t => D t j) 0) (hz : AnalyticAt ℝ z 0) (k : Bool) :
    AnalyticAt ℝ (fun t => branch F j K a₀ b (D t) (z t) k) 0 := by
  cases k
  · exact analytic_times (((N.pre (inner F b) (measurable_inner ..)).analyticAt _).comp hz)
      (analytic_comp analyticAt_const (hd j))
  exact analytic_times (((N.pre (nextIn F a₀ b) (measurable_nextIn ..)).analyticAt _).comp
    (Flow.analytic_apply (hd true) hz)) analyticAt_const

theorem branch_in (D : Bool → Kernel) (z f : Table.Map Flow.Family) (p : Place) :
    branch F j K a₀ b D z true f p =
      D true z (nextIn F a₀ b p) *
        (trim (pairLimit F K) (splitRatio F j a₀ b true p) * f (outer F b p)) :=
  congrArg (fun t => t * skip F j K a₀ b f p)
    (N.pre_apply (nextIn F a₀ b) (measurable_nextIn ..) (D true z) p)

theorem branch_out (D : Bool → Kernel) (z f : Table.Map Flow.Family) (p : Place) :
    branch F j K a₀ b D z false f p =
      z (inner F b p) * (trim (pairLimit F K) (splitRatio F j a₀ b false p) *
        D j f (nextOut F b p)) :=
  congrArg (fun t => t * descend F j K a₀ b (D j f) p)
    (N.pre_apply (inner F b) (measurable_inner ..) z p)

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
