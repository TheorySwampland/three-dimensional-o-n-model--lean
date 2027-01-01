module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Compose
public import Mathlib.Analysis.Analytic.Constructions

/-! Bound a geometric coefficient on all inputs by zeroing those over budget. Once the comparison is verified the original product is recovered exactly. -/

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

variable {C : ℝ}

def trim (C x : ℝ) := if |x| ≤ C then x else 0

theorem trim_measurable {s : P → ℝ} (hs : Measurable s) (C : ℝ) :
    Measurable fun x => trim C (s x) :=
  Measurable.ite (measurableSet_le hs.abs measurable_const) hs measurable_const

theorem trim_bound (hC : 0 ≤ C) (x : ℝ) : |trim C x| ≤ C := by
  unfold trim
  split
  · assumption
  rwa [abs_zero]

def pull (hC : 0 ≤ C) (s : P → ℝ) (hs : Measurable s)
    (f : P → Q) (hf : Measurable f) : Map P Q :=
  N.pull f (fun x => trim C (s x)) hf (trim_measurable hs C) hC (fun _ => trim_bound hC _)

theorem normal_control (hC : 0 ≤ C) {s : P → ℝ} (hs : Measurable s)
    {f : P → Q} (hf : Measurable f) : Normal (pull hC s hs f hf) :=
  normal_pull hf (trim_measurable hs C) hC _

theorem pull_apply (hC : 0 ≤ C) {s : P → ℝ} (hs : Measurable s)
    {f : P → Q} (hf : Measurable f) (g : Table.Map Q) (x : P) :
    pull hC s hs f hf g x = trim C (s x) * g (f x) := rfl

theorem pull_exact (hC : 0 ≤ C) {s : P → ℝ} (hs : Measurable s)
    {f : P → Q} (hf : Measurable f) (g : Table.Map Q) (x : P) (h : |s x| ≤ C) :
    pull hC s hs f hf g x = s x * g (f x) := by
  rw [pull_apply,trim,ite_eq_left h]

theorem analytic_comp {f : ℝ → Map P Q} {g : ℝ → Map Q R}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    AnalyticAt ℝ (fun t => (f t).comp (g t)) 0 :=
  ((ContinuousLinearMap.compL ℝ (Table.Map R) (Table.Map Q) (Table.Map P)).analyticAt_bilinear _).comp
    (hf.prod hg)

theorem analytic_times {f : ℝ → Table.Map P} {g : ℝ → Map P Q}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    AnalyticAt ℝ (fun t => (times (f t)).comp (g t)) 0 :=
  analytic_comp (((times (P := P)).analyticAt _).comp hf) hg

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
