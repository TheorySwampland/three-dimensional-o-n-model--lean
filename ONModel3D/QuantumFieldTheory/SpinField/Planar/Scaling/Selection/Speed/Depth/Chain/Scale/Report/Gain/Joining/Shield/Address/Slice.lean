module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Position

/-! The register can be outside the domain when no new site is recorded. The per-leg budget is unchanged and does not charge a new cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

open Network Network.Flow Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Acceleration.Start
open Acceleration.Start.Local (budget budget_nonneg Row)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {u v r B C K H c t : ℝ} {X Y U V : Finset Site} {a η θ : Wide}
    {w z : Flow.Family} {n m : ℕ} {i : Item} {x y : Site}

structure Slice (F : Frame κ) (u r : ℝ) (X : Finset Site) (C : ℝ) where
  run : Fiber F u r X → N (Site × Fiber F u r X)
  test : ∀ f, Measurable fun w => N.eval _ (run w) f
  nonneg : 0 ≤ C
  bound : ∀ w, ‖run w‖ ≤ budget F X w.val * C

namespace Slice

def bare (hw : η.val < θ.val) (hB : 1 ≤ B)
    (P : ∀ (_ : Wide) (j : ℕ), Slice F u r X (B^(j+1))) : Bare F u r X η θ B where
  run a j := (P a j).run
  one := hB
  room := hw
  test a j := (P a j).test
  cost a _ _ j := (P a j).bound

def enlarge (P : Slice F u r X B) (h : B ≤ C) : Slice F u r X C where
  run := P.run
  test := P.test
  nonneg := P.nonneg.trans h
  bound w := (P.bound w).trans (mul_le_mul_of_nonneg_left h (budget_nonneg ..))

def discount (P : Slice F u r X B) (hc : 1 ≤ c) : Slice F u r X B where
  run w := Row.reduce hc (Row.depth w) (P.run w)
  test f := by
    let g := fun p : Fiber F u r X × ℕ => N.eval _ (P.run p.1) (Row.testAt hc p.2 f)
    have hg : Measurable g := measurable_from_prod_countable_left fun n =>
      P.test (Row.testAt hc n f)
    exact hg.comp (measurable_id.prodMk Row.depth_measurable)
  nonneg := P.nonneg
  bound w := ((Row.reduce hc (Row.depth w)).le_of_opNorm_le_of_le
    (Row.reduce_norm hc _) (P.bound w)).trans_eq (one_mul _)

variable {ι : Type} {b : ι → ℝ} (P : ∀ i, Slice F u r X (b i)) (h : HasSum b C)

include h in
theorem summable (w : Fiber F u r X) : Summable fun i => (P i).run w :=
  Summable.of_norm_bounded (h.summable.mul_left (budget F X w.val))
    (fun i => (P i).bound w)

include h in
theorem evaluate (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ (∑' i, (P i).run w) f = ∑' i, N.eval _ ((P i).run w) f :=
  ((ContinuousLinearMap.apply ℝ ℝ f).comp (N.eval _)).map_tsum (summable P h w)

def series [Countable ι] : Slice F u r X C where
  run w := ∑' i, (P i).run w
  test f := by
    simp only [evaluate P h]
    exact Measurable.tsum fun i => (P i).test f
  nonneg := h.tsum_eq ▸ tsum_nonneg (fun i => (P i).nonneg)
  bound w := tsum_of_norm_bounded (h.mul_left (budget F X w.val)) (fun i => (P i).bound w)

def total [Fintype ι] : Slice F u r X (∑ i, b i) := series P (hasSum_fintype b)

theorem total_run [Fintype ι] (w : Fiber F u r X) :
    (total P).run w = ∑ i, (P i).run w := tsum_fintype _

end Slice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
