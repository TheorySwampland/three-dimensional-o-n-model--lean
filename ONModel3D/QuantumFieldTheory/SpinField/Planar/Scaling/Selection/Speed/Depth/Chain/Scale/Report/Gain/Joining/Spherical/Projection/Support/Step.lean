module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Tower.Splice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The one-graph rule at each translated child suffices both for
propagation on the selected array and for the transverse estimate. -/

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

def Step (c : Canvas (Cell (n*b))) (d : Canvas (Cell n))
    (u : Port G W K) (v : Port H W K)
    (A : ↥(c.space ℝ G) →L[ℝ] ↥(d.space ℝ H))
    (μ : ℝ) (T : Point 2 → W →L[ℝ] W) : Prop :=
  ∀ y : Cell n, ∀ i : Cell.Digit b, ∀ x : W,
    A (c.inject ℝ G {y.child i} (u.pack (y.child i) x)) =
      d.inject ℝ H {y} (v.pack y (T (Band.shift μ y (y.child i)) x))

theorem Step.propagates {R : ℝ} (hs : c.Step d u v A μ T) (hk : 0 ≤ K) (he : K ≤ R)
    (r : Z → Cell (n*b) → ℝ) (r' : Z → Cell n → ℝ) :
    Tower.Propagates (c.site G u hk he r) (d.site H v hk he r') A μ T := by
  intro x
  change A (c.put G u x) = d.put H v _
  rw [put_apply,put_apply,map_sum,← Equiv.sum_comp (Cell.split n b),Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [map_sum,map_sum]
  exact sum_congr rfl fun i _ => hs y i _

theorem Step.transverse (hs : c.Step d u v A μ T) (w : ∀ z, First.Layer (T z) q s L C h)
    (hk : 0 ≤ K) (hc : 0 ≤ C) (hh : 0 ≤ h) (y : Cell n) (i : Cell.Digit b)
    (a : G {y.child i}) (ha : q ((u.pack (y.child i)).symm a) = 0) :
    ‖A (c.inject ℝ G {y.child i} a)‖ ≤ K^2*C*h*‖a‖ := by
  let z := Band.shift μ y (y.child i)
  let x := (u.pack (y.child i)).symm a
  have he : A (c.inject ℝ G {y.child i} a) =
      d.inject ℝ H {y} (v.pack y (T z x)) := by
    simpa only [x,z,ContinuousLinearEquiv.apply_symm_apply] using hs y i x
  have hx : ‖x‖ ≤ K * ‖a‖ :=
    (u.pack (y.child i)).symm.toContinuousLinearMap.le_of_opNorm_le (u.left _) _
  rw [he,d.inject_norm ℝ H _ (d.point _)]
  refine ((v.pack y).toContinuousLinearMap.le_of_opNorm_le (v.right _) _).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (((w z).high x ha).trans
    (mul_le_mul_of_nonneg_left hx (by positivity))) hk) ?_
  exact le_of_eq (by ring)

end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
