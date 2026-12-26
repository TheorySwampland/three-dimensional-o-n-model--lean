module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Row
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bands.Definition

/-! The cost of a position change in either of the sampled worlds is uniform in the mesh and the marked set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot

open Finset MeasureTheory PhaseDiagram LeeYang
open Four.Stream
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ C R b s h δ y θ : ℝ}
variable (G : Graph N V E)

variable [DecidableEq V] [DecidableEq E]

private theorem higher {X : Type} [MeasurableSpace X] (μ : Measure X) {a b : ℝ}
    (h : a ≤ b) : ENNReal.ofReal a • μ ≤ ENNReal.ofReal b • μ := by
  refine Measure.le_iff.mpr fun S _ => ?_
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _

variable [Fintype V] [Fintype E]

theorem map_move (h : Allow C δ) (θ : ℝ) (neg : Bool) (j : Site V E) :
    (Fill.fresh G).map (move G C δ θ neg j) ≤
      ENNReal.ofReal (price N G.β) • Fill.fresh G := by
  cases j with
  | inl i =>
    have : Nonempty (Spin N) := nonempty_of_isProbabilityMeasure (sphereLaw N)
    have hm := Push.measurable_undo G.axes θ δ neg
    have h₁ := map_single i hm ENNReal.ofReal_ne_top (Push.map_undo_le G.axes h.pos h.half θ neg)
    refine le_trans ?_ (higher (Fill.fresh G) (a := (2:ℝ)^(N:ℕ))
      (le_add_of_nonneg_right (Disc.cost_pos G.β).le))
    exact map_left (Measure.pi fun _ : Center E => Normal.gauss G.β 0)
      (measurable_single i hm) h₁
  | inr e =>
    have hm := Disc.measurable_lift C δ θ neg
    have h₁ := map_row e hm ENNReal.ofReal_ne_top (Disc.map_lift G.pos h.pos h.half h.small θ neg)
    refine le_trans ?_ (higher (Fill.fresh G) (a := Disc.cost G.β)
      (le_add_of_nonneg_left (by positivity : 0 ≤ (2:ℝ)^(N:ℕ))))
    exact map_right (prior V N) (measurable_row e hm) h₁

theorem map_revise (h : Allow C δ) (θ : ℝ) (neg : Bool) (j : Site V E) (m : ℕ) (Δ : ℝ) :
    (Fill.freshWorld G m Δ).map (revise G C δ θ neg j) ≤
      ENNReal.ofReal (price N G.β) • Fill.freshWorld G m Δ :=
  map_left (Mesh.law m (Index E) Δ) (measurable_move G C δ θ neg j) (map_move G h θ neg j)

theorem map_couple (h : Allow C δ) (θ : ℝ) (neg : Bool) (j : Site V E) (I : Finset E)
    (m : ℕ) (Δ : ℝ) :
    (Bands.reference G m Δ).map (couple G C δ θ neg j I) ≤
      ENNReal.ofReal (price N G.β) • Bands.reference G m Δ := by
  have hm := measurable_revise G m C δ θ neg j
  have hp := map_revise G h θ neg j m Δ
  unfold couple
  split
  · exact map_right _ hm hp
  · exact map_left _ hm hp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot
end
