module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Tower.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Band.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.First.Layer
import Mathlib.Tactic.Linarith

/-! Restrict the transfer on one-cell activities to the near-center
children and distribute the inverse on this same selection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

namespace Tower

variable {V E W X Z : Type*} [Fintype X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {K C : ℝ}

open Atlas
open QFTInfra.Foundation (Point)

variable {n b : ℕ} {c κ μ τ a h : ℝ}
    {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {x : Site V W (Cell (n*b)) Z K} {y : Site V' W (Cell n) Z K}
    {q : W →L[ℝ] E} {s : E →L[ℝ] W} {A : V →L[ℝ] V'}
    {L : E ≃L[ℝ] E} {T : Point 2 → W →L[ℝ] W}

def Propagates (x : Site V W (Cell (n*b)) Z K) (y : Site V' W (Cell n) Z K)
    (A : V →L[ℝ] V') (μ : ℝ) (T : Point 2 → W →L[ℝ] W) : Prop :=
  ∀ v, A (x.put v) = y.put fun u => ∑ i : Cell.Digit b,
    T (Band.shift μ u (u.child i)) (v (u.child i))

theorem restrict (p : Choice b c κ) (hp : Propagates x y A μ T)
    (v : Cell n → ↥p.S → W) : A (x.put (place (p.pick n) v)) =
      y.put fun u => ∑ i : ↥p.S, T (Band.shift μ u (u.child i.val)) (v u i) := by
  rw [hp]
  refine congrArg y.put (funext fun u => ?_)
  let f (i : Cell.Digit b) := T (Band.shift μ u (u.child i)) (place (p.pick n) v (u.child i))
  have hz (i : Cell.Digit b) (_ : i ∈ univ) (hi : i ∉ p.S) : f i = 0 := by
    have he : u.child i ∉ Set.range (p.pick n) := by
      rintro ⟨⟨w,j⟩,hj⟩
      have h₁ : (w,j.val) = (u,i) := Cell.child_injective n b hj
      have hj' : j.val = i := congrArg Prod.snd h₁
      exact hi (hj' ▸ j.property)
    unfold f
    rw [place_off _ _ he,map_zero]
  change ∑ i, f i = _
  rw [← sum_subset (subset_univ p.S) hz,← sum_coe_sort]
  refine sum_congr rfl fun i _ => ?_
  have he : place (p.pick n) v (u.child i.val) = v u i := place_on (p.pick n) v u i
  unfold f
  rw [he]

def edge (p : Choice b c κ) (hk : 0 < κ) (hc : 0 ≤ c) (hμ : 24 ≤ μ)
    (ho : 1 ≤ C) (hb : budget C κ ≤ K) (hp : Propagates x y A μ T)
    (w : ∀ z, First.Layer (T z) q s L C h)
    (hL : ∀ v, ‖L.symm v‖ ≤ C*b^3*‖v‖)
    (hw : ∀ z, ‖z‖ ≤ c → ‖1-q.comp (w z).A‖ ≤ 1/2)
    (z : Z → Space) (hx : ∀ t, x.r t = rate (n*b) τ a (z t))
    (hy : ∀ t, y.r t = rate n τ a (z t))
    (ha : 0 < a) (hτ : 0 ≤ τ) (ht : τ ≤ log 2) (he : c/n ≤ a) :
    Edge x y q s A ↥p.S where
  pick := p.pick n
  near t u i := by rw [hx,hy]; exact p.weight ha hτ ht he _ _ _
  L := L
  inverse v := (hL v).trans (mul_le_mul_of_nonneg_right
    ((p.pays hk ho).trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))) (norm_nonneg _))
  moved u i := (w (Band.shift μ u (u.child i.val))).A
  cost u i := (w (Band.shift μ u (u.child i.val))).cost.trans ((le_max_left ..).trans hb)
  close u i := hw _ ((Band.close hμ u i.val hc (p.close u i)).trans (by linarith))
  step v := by
    rw [restrict p hp]
    exact congrArg y.put (funext fun u => sum_congr rfl fun i _ => (w _).low _)

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
