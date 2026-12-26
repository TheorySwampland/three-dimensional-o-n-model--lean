module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Allow

/-! Lift a continuum one-leg estimate to all lattice representatives of
a fixed closed ball along the splitting ultrafilter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter QFTInfra.Foundation
open Cloud (Stage cluster points)
open NonGaussian.Harmonic.Spatial (point)
open Collision.Odd (response normal averageSingle)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
  {Δ H B R ζ ε L : ℝ} {d : ℕ} {X Y : List (Point 2)} {b : ℕ → ℝ}

/-- The separating wall can depend on the limit point of the selected
leg. No common wall or convergence rate over the ball is required. -/
theorem Admits.source_of_ball (ha : Admits H B d X Y) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hc : CollisionLaw μ Δ b)
    (hL : |L| ≤ R) (_hζ : 0 < ζ) (hε : 0 < ε)
    (h0 : ∀ x : Point 2, ‖x‖ ≤ ζ → ∃ w : Ring.Wall,
      w.gap x < 0 ∧ ∀ u ∈ X ++ Y, 0 < w.gap u)
    (he : ∀ x : Point 2, ‖x‖ ≤ ζ → |response ν z Δ B [x] [] X Y - L| ≤ ε/2) :
    Source ν z Δ H R ζ ε B d X Y L := by
  have hu : ∀ᶠ a in (cluster : Filter Stage), ∀ i : Site, ‖point a.2 i‖ ≤ ζ →
      |averageSingle Ring.Stack.empty ν z a.2 Δ B (points X a) (points Y a) i - L| ≤ ε := by
    refine Cloud.eventual_uniform (S := fun a => {i : Site | ‖point a.2 i‖ ≤ ζ})
      (H := fun a i => |averageSingle Ring.Stack.empty ν z a.2 Δ B
        (points X a) (points Y a) i - L| ≤ ε) ?_
    intro p hp
    let x := limUnder (cluster : Filter Stage) (fun a => point a.2 (p a))
    have ht : Tendsto (fun a : Stage => point a.2 (p a)) (cluster : Filter Stage) (𝓝 x) :=
      Cloud.tendsto_limUnder_of_bounded ⟨ζ,hp⟩
    have hx : ‖x‖ ≤ ζ := le_of_tendsto ht.norm hp
    obtain ⟨w, hxw, hw⟩ := h0 x hx
    have hr : Tendsto (fun a : Stage => averageSingle Ring.Stack.empty ν z a.2 Δ B
        (points X a) (points Y a) (p a)) (cluster : Filter Stage)
          (𝓝 (response ν z Δ B [x] [] X Y)) := by
      refine ((Odd.tendsto_raw_single h hg hc ht hxw hw ha.disjoint).div_const
        (normal Δ B Y.length)).congr' (Eventually.of_forall fun a => ?_)
      simp only [Odd.averageSingle_empty h.free, points, List.length_map]
    filter_upwards [Metric.tendsto_nhds.mp hr _ (half_pos hε)] with a hdist
    rw [Real.dist_eq] at hdist
    exact (abs_sub_le _ (response ν z Δ B [x] [] X Y) _).trans
      ((add_le_add hdist.le (he x hx)).trans_eq (add_halves _))
  exact (ha.exterior.and hu).mono fun _ hh => ⟨hh.1,hL,hh.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
