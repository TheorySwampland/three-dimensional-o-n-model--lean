module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Sheet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A singleton transfer may also emit a mixed graph in an
absolute chart. Only its projected low coordinate must be common
across cells. The high estimate holds in the full carrier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

open Projection.Orientation

namespace Variable

variable {n b m : ℕ} {μ c : ℝ}


open Tower

variable {W E Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k K C D κ γ a τ : ℝ}
    {x : Sheet W k (n*b)} {y : Sheet W k n}
    {A : x.V →L[ℝ] y.V} {T : Point 2 → W →L[ℝ] W}
    {f : Tower.Kernel W E b γ c C}



structure Rule (x : Sheet W k (n*b)) (y : Sheet W k n) (A : x.V →L[ℝ] y.V)
    (μ γ c C K : ℝ) (q : W →L[ℝ] E) (s : E →L[ℝ] W) (T : Point 2 → W →L[ℝ] W) where
  localMap : Cell n → Cell.Digit b → W →L[ℝ] W
  send : ∀ u : Cell n, ∀ i : Cell.Digit b, ∀ v : W,
    A (x.c.inject ℝ x.G {u.child i} (x.u.pack (u.child i) v)) =
      y.c.inject ℝ y.G {u} (y.u.pack u (localMap u i v))
  high : ∀ u i w, q w = 0 → ‖localMap u i w‖ ≤ C*(b:ℝ)^(-γ)*‖w‖
  read : ∀ u i v, q (localMap u i (s v)) = q (T (offset μ u (u.child i)) (s v))
  cost : ∀ u i, ‖offset μ u (u.child i)‖ ≤ c → ∀ v,
    ‖localMap u i (s v)‖ ≤ K/2 * ‖q (T (offset μ u (u.child i)) (s v))‖

theorem Rule.column (h : Rule x y A μ γ c C K f.q f.s f.T) (hk : 0 ≤ k) (hd : k^2*C ≤ D)
    (u : Cell n) (i : Cell.Digit b) (v : x.G {u.child i})
    (hv : f.q ((x.u.pack (u.child i)).symm v) = 0) :
    Canvas.Column A (around n b 2) (D*(b:ℝ)^(-γ)) {u.child i} v := by
  let w := (x.u.pack (u.child i)).symm v
  let m := y.u.pack u (h.localMap u i w)
  have he : A (x.c.inject ℝ x.G {u.child i} v) = y.c.inject ℝ y.G {u} m := by
    simpa only [m,w,ContinuousLinearEquiv.apply_symm_apply] using h.send u i w
  have hz (t : Finset (Cell n)) (ht : t ≠ {u}) :
      Canvas.amount A {u.child i} v t = 0 := by
    rw [Canvas.amount,he,y.c.at_other ℝ y.G ht,norm_zero]
  constructor
  · rw [sum_eq_single_of_mem {u} (y.c.point u) (fun t _ ht => hz t ht),Canvas.amount,he,
      y.c.at_inject ℝ y.G _ (y.c.point u)]
    have hc := zero_le_one.trans f.one
    have hf : ‖w‖ ≤ k*‖v‖ := (x.u.pack _).symm.toContinuousLinearMap.le_of_opNorm_le (x.u.left _) _
    refine ((y.u.pack u).toContinuousLinearMap.le_of_opNorm_le (y.u.right u) _).trans ?_
    refine (mul_le_mul_of_nonneg_left ((h.high u i w hv).trans
      (mul_le_mul_of_nonneg_left hf (by positivity))) hk).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd
      (by positivity)) (norm_nonneg _))
    exact le_of_eq (by ring)
  intro t _ ht j hj
  have he' : t = {u} := Classical.byContradiction fun H => ht (hz t H)
  subst t
  rw [mem_singleton.mp hj]
  refine ⟨_,mem_singleton_self _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  exact (Cell.child_dist u i (by norm_num : (0:ℝ) ≤ 1/2) (fun _ => offset_bound _)).trans_eq
    (by norm_num)

end Variable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
