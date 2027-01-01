module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Holomorphic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Cost

/-! A finite table of joint readings determines a graph layer, including its complex extension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word


open Reference Reference.Tuning Finset Translation.Vacuum
open Projection (Canvas)
open scoped Classical Topology

variable {X V : Type} [Fintype X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {c : Canvas X} {ι : V →L[ℝ] ↥(c.space ℂ G)} {σ : V →L[ℝ] V}

structure Table (c : Canvas X) (ι : V →L[ℝ] ↥(c.space ℂ G)) (σ : V →L[ℝ] V) where
  H : Gas X
  count : ℕ
  positive : 0 < count
  joint : ∀ s : Finset (Finset X), ContinuousMultilinearMap ℂ (fun i : s => G i.val) ℂ
  empty : joint ∅ 0 = 1
  real : ∀ s ∈ (blocks H).families c.live, ∀ x,
    (joint s (fun i => c.atSet ℂ G i.val (ι x))).im = 0
  even : ∀ s ∈ (blocks H).families c.live, ∀ x,
    joint s (fun i => c.atSet ℂ G i.val (ι (σ x))) =
    joint s (fun i => c.atSet ℂ G i.val (ι x))

namespace Table

variable (t : Table c ι σ)

def layer : Layer V where
  X := X
  H := t.H
  S := c.live
  count := t.count
  positive := t.positive
  A := MvPolynomial (Σ i, G i) ℂ
  read := value (fun s => t.joint s)
  graph x i := MvPolynomial.X (Sigma.mk i (c.atSet ℂ G i (ι x)))
  sign := σ

def term (s : Finset (Finset X)) (z : ↥(c.space ℂ G)) :=
  t.joint s (fun i => c.atSet ℂ G i.val z)

def total (z : ↥(c.space ℂ G)) :=
  ∑ s ∈ (blocks t.H).families c.live, t.term s z

omit [Fintype X] in
theorem measured (x : V) : t.layer.Z x = (t.total (ι x)).re := by
  unfold Layer.Z Gas.partition total
  rw [map_sum]
  apply congrArg Complex.re
  exact sum_congr rfl fun s _ =>
    value_prod (fun s => t.joint s) s (fun i => c.atSet ℂ G i (ι x))

theorem analytic (z : ↥(c.space ℂ G)) : AnalyticAt ℂ t.total z := by
  unfold total
  refine analyticAt_fun_sum _ fun s _ => ?_
  exact (t.joint s).analyticAt.comp
    (AnalyticAt.pi (f := fun i : s => c.atSet ℂ G i.val)
      fun i => (c.atSet ℂ G i.val).analyticAt z)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word
end
