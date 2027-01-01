module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.High
import Mathlib.Tactic.Positivity

/-! Use the transverse price for every singleton. Only nonsingleton
inputs require a separate bound on the sum of registered graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

namespace Canvas

variable {n b : ℕ} {W Z E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K C D h μ : ℝ}
    {G : Finset (Cell (n*b)) → Type*} {H : Finset (Cell n) → Type*}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℝ (G s)]
    [∀ s, NormedAddCommGroup (H s)] [∀ s, NormedSpace ℝ (H s)]
    {c : Canvas (Cell (n*b))} {d : Canvas (Cell n)}
    {u : Port G W K} {v : Port H W K}
    {A : ↥(c.space ℝ G) →L[ℝ] ↥(d.space ℝ H)}
    {T : Point 2 → W →L[ℝ] W}
    {q : W →L[ℝ] E} {s : E →L[ℝ] W} {L : E ≃L[ℝ] E}

variable {N : Cell n → Finset (Cell (n*b))}

theorem Step.column (hs : c.Step d u v A μ T) (w : ∀ z, First.Layer (T z) q s L C h)
    (hk : 0 ≤ K) (hc : 0 ≤ C) (hh : 0 ≤ h) (hd : K^2*C*h ≤ D)
    (y : Cell n) (i : Cell.Digit b) (hy : y.child i ∈ N y) (a : G {y.child i})
    (ha : q ((u.pack (y.child i)).symm a) = 0) : Column A N D {y.child i} a := by
  have hz (t : Finset (Cell n)) (ht : t ≠ {y}) : amount A {y.child i} a t = 0 := by
    have he := hs y i ((u.pack (y.child i)).symm a)
    rw [ContinuousLinearEquiv.apply_symm_apply] at he
    rw [amount,he,d.at_other ℝ H ht,norm_zero]
  constructor
  · rw [sum_eq_single_of_mem {y} (d.point y) (fun t _ ht => hz t ht)]
    refine ((d.atSet ℝ H {y}).le_of_opNorm_le (d.coordinate ℝ H {y}) _).trans ?_
    rw [one_mul]
    exact (hs.transverse w hk hc hh y i a ha).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  intro t _ ht j hj
  have he : t = {y} := Classical.byContradiction fun h => ht (hz t h)
  subst t
  rw [mem_singleton.mp hj]
  exact ⟨_,mem_singleton_self _,hy⟩

theorem Step.move (hs : c.Step d u v A μ T) (w : ∀ z, First.Layer (T z) q s L C h)
    (hk : 0 ≤ K) (hc : 0 ≤ C) (hh : 0 ≤ h) (hd : K^2*C*h ≤ D)
    (hn : ∀ y : Cell n, ∀ i : Cell.Digit b, y.child i ∈ N y)
    (hm : ∀ t ∈ c.live, (∀ x : Cell (n*b), t ≠ {x}) → ∀ a : G t, Column A N D t a)
    (x : ↥(c.space ℝ G)) (hx : bundle (fun _ => q) (c.get G u x) = 0) :
    ∃ t : Move (c.family ℝ G) (d.family ℝ H) N D, t.Transfers x (A x) := by
  refine Canvas.move A x (le_trans (by positivity) hd) fun t ht => ?_
  by_cases h : ∃ i, t = {i}
  · obtain ⟨i,rfl⟩ := h
    obtain ⟨⟨y,j⟩,rfl⟩ := (Cell.split n b).surjective i
    exact hs.column w hk hc hh hd y j (hn y j) _ (congrFun hx _)
  exact hm t ht (not_exists.mp h) _

end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
